//! Which solver call was the first this module made. Z3 starts up inside
//! that call, so its time is not like the others', and the language's record
//! of a run cannot say so: it knows one run, not the life of the module.
//! A run that never reached the solver leaves the next run's first call
//! the first.

use std::sync::atomic::{AtomicBool, Ordering};

use serde_json::{Value, json};

/// The key added to the `trace` of the reply that holds the first call:
/// the index of that step.
pub const KEY: &str = "studio_first_solver_call";

/// `reply` as it is, or with the first solver step of its trace marked
/// when `called` does not yet say this module has asked the solver.
pub fn mark(reply: String, called: &AtomicBool) -> String {
    if called.load(Ordering::Relaxed) {
        return reply;
    }
    let Ok(mut whole) = serde_json::from_str::<Value>(&reply) else {
        return reply;
    };
    let steps = whole.pointer("/trace/steps").and_then(Value::as_array);
    let first = steps.and_then(|steps| steps.iter().position(|step| step["kind"] == "solver"));
    let (Some(first), Some(trace)) = (first, whole["trace"].as_object_mut()) else {
        return reply;
    };
    called.store(true, Ordering::Relaxed);
    trace.insert(KEY.to_owned(), json!(first));
    whole.to_string()
}
