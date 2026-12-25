#![forbid(unsafe_code)]
//! Finds proofs. It runs Z3 and every step of a search, and keeps the trace.
//! Nothing here is trusted: what it writes is checked like typed text.
mod events;
pub mod evidence;
mod mixed;
#[cfg(all(unix, not(target_family = "wasm")))]
mod process;
mod search;
mod sexpr;
mod solver;
mod trace;
mod words;

#[cfg(all(unix, not(target_family = "wasm")))]
pub use process::solve;
pub use search::suggest_steps_source;
pub use sexpr::SExpr;

#[derive(Default, Debug)]
pub struct Observation {
    pub output: String,
    pub assertions: Vec<String>,
    pub events: Vec<String>,
    pub run: u64,
}
