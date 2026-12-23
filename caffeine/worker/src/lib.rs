#![forbid(unsafe_code)]

//! Solver entry point for a disposable host. Native workers serve one query
//! per process. An Emscripten worker can run successive queries in fresh
//! contexts. Only pass source across the browser boundary: arbitrary SMT
//! commands could modify global options between calls.

use caffeine_discovery::Observation;

/// Return the full session reply, including per-case observations and a
/// kernel-checked proposal if reconstruction succeeded.
pub fn suggest_source(source: &str) -> String {
    caffeine_front::service::suggest_source(source, solve)
}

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

/// Run only the bundled sort-specialization example. The source language
/// cannot express this query. Its case is for inspection and has no proof.
pub fn specialization_example() -> Result<String, String> {
    caffeine_front::service::specialization_example(solve)
}

/// Suggest explicit Steps lines in a disposable solver host. The ordinary
/// Steps checker replays the full proposed source without solver access.
pub fn suggest_steps_source(source: &str) -> String {
    caffeine_front::service::suggest_steps_source(source, solve)
}
