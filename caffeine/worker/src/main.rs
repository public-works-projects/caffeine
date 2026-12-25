#![forbid(unsafe_code)]

use caffeine_harness::evidence::{Frame, Message, build_id, invalid};
use std::io;
use std::os::{fd::AsFd, unix::net::UnixStream};

fn main() -> io::Result<()> {
    // fd 0 is the child's end of a private socket pair. stdout and stderr
    // are never parsed, even if native code writes messages there.
    let mut channel = UnixStream::from(io::stdin().as_fd().try_clone_to_owned()?);
    let request = Frame::read(&mut channel, build_id()?, None, 0)?;
    let Message::Query(script) = request.payload else {
        return Err(invalid("expected a query"));
    };
    let mut seq = 0;
    let mut reply = |payload| {
        seq += 1;
        Frame::new(request.run, seq, payload)?.send(&mut channel)
    };
    match caffeine_z3::solve(&script) {
        Ok(obs) => {
            reply(Message::Assertions(obs.assertions))?;
            for batch in obs.events.chunks(128) {
                reply(Message::Events(batch.to_vec()))?;
            }
            reply(Message::Result(obs.output))?;
        }
        Err(msg) => reply(Message::Failed(msg))?,
    }
    Ok(())
}
