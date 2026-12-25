#![forbid(unsafe_code)]

//! Solver entry point for a disposable host. Native workers serve one query
//! per process. An Emscripten worker can run successive queries in fresh
//! contexts. Only pass source across the browser boundary: arbitrary SMT
//! commands could modify global options between calls.

use caffeine_harness::Observation;

fn solve(script: String) -> Result<Observation, String> {
    let result = caffeine_z3::solve(&script)?;
    Ok(Observation {
        output: result.output,
        assertions: result.assertions,
        events: result.events,
        // Only the native transport allocates process request IDs.
        run: 0,
    })
}

/// Suggest explicit lines in a disposable solver host. The ordinary checker
/// replays the full proposed source without solver access.
pub fn suggest_steps_source(source: &str) -> String {
    caffeine_harness::suggest_steps_source(source, solve)
}
