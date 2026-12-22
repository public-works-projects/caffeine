#![forbid(unsafe_code)]

#[cfg(all(unix, not(target_family = "wasm")))]
mod process;
mod sexpr;
pub mod snapshot;

#[cfg(all(unix, not(target_family = "wasm")))]
pub use process::solve as solve_close;
pub use sexpr::SExpr;

#[derive(Default, Debug)]
pub struct Observation {
    pub output: String,
    pub assertions: Vec<String>,
    pub events: Vec<String>,
    pub run: u64,
}

#[cfg(any(not(unix), target_family = "wasm"))]
pub fn solve_close(_script: String) -> Result<Observation, String> {
    Err("native process discovery unavailable here, provide a solver callback".into())
}
