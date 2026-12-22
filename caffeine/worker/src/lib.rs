#![forbid(unsafe_code)]

//! The in-process end of a solver request. The native host runs it once per
//! subprocess. Studio can inject it into a session inside its Wasm worker.

use caffeine_discovery::Observation;

pub fn solve(script: String) -> Result<Observation, String> {
    let result = caffeine_z3::solve(&script)?;
    Ok(Observation {
        output: result.output,
        assertions: result.assertions,
        events: result.events,
        // Only the native transport allocates process request IDs.
        run: 0,
    })
}
