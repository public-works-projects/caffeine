#![forbid(unsafe_code)]
//! Walks through a file, asks the propagator at each line, and says what is
//! proved and on what it rests.
pub mod guard;
pub mod measure;
pub mod offers;
pub mod program;
pub mod reach;
pub mod replay;
pub mod standing;
