use caffeine_evidence::{Frame, LIMIT, Message, build_id, invalid};
use std::io::{self, Read};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

#[derive(Default, Debug)]
pub struct Observation {
    pub output: String,
    pub assertions: Vec<String>,
    pub events: Vec<String>,
    pub run: u64,
}

fn receive(mut input: impl Read, run: u64, build: &str) -> io::Result<Observation> {
    let mut result = Observation {
        run,
        ..Observation::default()
    };
    let mut bytes = 0;
    for seq in 1..=1024 {
        let frame = Frame::read(&mut input, build, Some(run), seq)?;
        match frame.payload {
            Message::Assertions(items) if seq == 1 => {
                bytes += items.iter().map(|s| s.len() + 1).sum::<usize>();
                result.assertions = items;
            }
            Message::Events(items) if seq > 1 && items.len() <= 128 => {
                bytes += items.iter().map(|s| s.len() + 1).sum::<usize>();
                result.events.extend(items);
            }
            Message::Result(answer) if seq > 1 => {
                if input.read(&mut [0])? != 0 {
                    return Err(invalid("trailing worker data"));
                }
                result.output = answer;
                return Ok(result);
            }
            Message::Failed(reason) => return Err(invalid(format!("solver worker: {reason}"))),
            _ => return Err(invalid("unexpected worker message")),
        }
        if bytes > LIMIT {
            return Err(invalid("worker event budget exceeded"));
        }
    }
    Err(invalid("too many worker frames"))
}

#[cfg(unix)]
pub fn solve(script: String) -> Result<Observation, String> {
    use std::os::{fd::OwnedFd, unix::net::UnixStream};
    use std::sync::mpsc;
    use std::time::Instant;
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let run = NEXT.fetch_add(1, Ordering::Relaxed);
    let build = build_id().map_err(|e| e.to_string())?;
    let worker = std::env::current_exe()
        .map_err(|e| e.to_string())?
        .with_file_name("caffeine-worker");
    let (mut socket, peer) = UnixStream::pair().map_err(|e| e.to_string())?;
    let interrupt = socket.try_clone().map_err(|e| e.to_string())?;
    let limit = Duration::from_secs(15);
    let deadline = Instant::now() + limit;
    let mut child = Command::new(&worker)
        .stdin(Stdio::from(OwnedFd::from(peer)))
        .stdout(Stdio::null())
        .spawn()
        .map_err(|e| format!("cannot launch worker {}: {e}", worker.display()))?;
    let (tx, rx) = mpsc::sync_channel(1);
    let channel = std::thread::spawn(move || {
        let exchange = || -> io::Result<Observation> {
            Frame::new(run, 0, Message::Query(script))?.send(&mut socket)?;
            socket.shutdown(std::net::Shutdown::Write)?;
            receive(&mut socket, run, build)
        };
        let _ = tx.send(exchange());
    });
    let result = (|| {
        let obs = rx
            .recv_timeout(limit)
            .map_err(|_| "worker timed out or disconnected".to_string())?
            .map_err(|e| format!("worker protocol failed: {e}"))?;
        loop {
            if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                if !status.success() {
                    return Err(format!("worker failed: {status}"));
                }
                return Ok(obs);
            }
            if Instant::now() >= deadline {
                return Err("worker exit timed out".into());
            }
            std::thread::sleep(Duration::from_millis(2));
        }
    })();
    if result.is_err() {
        let _ = interrupt.shutdown(std::net::Shutdown::Both);
        let _ = child.kill();
        let _ = child.wait();
    }
    let _ = channel.join();
    result
}

#[cfg(not(unix))]
pub fn solve(_script: String) -> Result<Observation, String> {
    Err("discovery requires a Unix worker build".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn result_must_be_complete_and_terminal() {
        let mut bytes = Vec::new();
        let message = |sequence, payload| Frame {
            sequence,
            payload,
            run: 11,
            build: "test".into(),
        };
        message(1, Message::Assertions(vec![]))
            .send(&mut bytes)
            .unwrap();
        assert!(receive(bytes.as_slice(), 11, "test").is_err());
        message(2, Message::Result("unsat".into()))
            .send(&mut bytes)
            .unwrap();
        assert_eq!(
            receive(bytes.as_slice(), 11, "test").unwrap().output,
            "unsat"
        );
        bytes.push(0);
        assert!(receive(bytes.as_slice(), 11, "test").is_err());
    }
}
