#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use std::io::{self, Error, ErrorKind, Read, Write};

/// A run has one fresh process and one dedicated full-duplex channel.
#[derive(Debug, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Frame {
    pub build: String,
    pub run: u64,
    pub sequence: u32,
    pub payload: Message,
}

#[derive(Debug, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub enum Message {
    Query(String),
    Assertions(Vec<String>),
    Events(Vec<String>),
    Result(String),
    Failed(String),
}

pub const LIMIT: usize = 8 * 1024 * 1024;
pub const BUILD: Option<&str> = option_env!("CAFFEINE_BUILD_ID");

impl Frame {
    pub fn new(run: u64, sequence: u32, payload: Message) -> io::Result<Self> {
        Ok(Self {
            build: build_id()?.to_string(),
            run,
            sequence,
            payload,
        })
    }
    pub fn send(&self, mut stream: impl Write) -> io::Result<()> {
        let bytes = serde_json::to_vec(self)?;
        if bytes.len() > LIMIT {
            return Err(invalid("frame too large"));
        }
        stream.write_all(&(bytes.len() as u32).to_be_bytes())?;
        stream.write_all(&bytes)?;
        stream.flush()
    }
    pub fn read(
        mut stream: impl Read,
        build: &str,
        run: Option<u64>,
        sequence: u32,
    ) -> io::Result<Self> {
        let mut prefix = [0u8; 4];
        stream.read_exact(&mut prefix)?;
        let length = u32::from_be_bytes(prefix) as usize;
        if length > LIMIT {
            return Err(invalid("frame too large"));
        }
        let mut bytes = vec![0; length];
        stream.read_exact(&mut bytes)?;
        let frame: Self = serde_json::from_slice(&bytes)?;
        if frame.build != build {
            return Err(invalid("worker build mismatch"));
        }
        if frame.sequence != sequence || run.is_some_and(|id| id != frame.run) {
            return Err(invalid("unexpected worker run or sequence number"));
        }
        Ok(frame)
    }
}

pub fn build_id() -> io::Result<&'static str> {
    BUILD.filter(|id| !id.is_empty()).ok_or_else(|| {
        invalid(
            "this build supports independent replay only. Run bash build-discovery.sh in caffeine/",
        )
    })
}

pub fn invalid(message: impl Into<String>) -> Error {
    Error::new(ErrorKind::InvalidData, message.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_complete_matching_frames_are_accepted() {
        let frame = Frame {
            build: "alpha".into(),
            run: 43,
            sequence: 1,
            payload: Message::Events(vec!["δ".into()]),
        };
        let mut bytes = Vec::new();
        frame.send(&mut bytes).unwrap();
        let read = |s: &[u8], build, run, seq| Frame::read(s, build, Some(run), seq);
        assert_eq!(read(&bytes, "alpha", 43, 1).unwrap(), frame);
        assert!(read(&bytes, "beta", 43, 1).is_err());
        assert!(read(&bytes, "alpha", 44, 1).is_err());
        assert!(read(&bytes, "alpha", 43, 2).is_err());
        for n in 0..bytes.len() {
            assert!(read(&bytes[..n], "alpha", 43, 1).is_err());
        }
        assert!(read(&[255; 4], "alpha", 43, 1).is_err());
    }
}
