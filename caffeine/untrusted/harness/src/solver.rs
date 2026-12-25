//! One call of Z3, with its row in the trace.
use crate::{Observation, trace::Trace};
use serde_json::{Value, json};

pub(crate) type Solver<'a> = dyn FnMut(String) -> Result<Observation, String> + 'a;

pub(crate) fn call_solver(
    script: String,
    page: &mut Value,
    solver: &mut Solver<'_>,
    trace: &Trace,
) -> Result<Observation, String> {
    let limit = script
        .lines()
        .find_map(|s| s.strip_prefix("; rlimit ")?.parse::<u32>().ok());
    let step = trace.start("solver", json!({"limit":limit}));
    let obs = solver(script);
    let count = obs.as_ref().ok().and_then(|o| {
        o.output.lines().find_map(|s| {
            s.strip_prefix("(:rlimit-count ")?
                .strip_suffix(')')?
                .parse::<u64>()
                .ok()
        })
    });
    step.cost(json!({"rlimit":limit, "rlimit_count":count}));
    let obs = match obs {
        Ok(o) => o,
        Err(error) => {
            step.finish("failed", json!({"error":error}));
            return Err(error);
        }
    };
    if let Err(error) = record_result(&obs, page) {
        step.finish("rejected", json!({"error":error}));
        return Err(error);
    }
    step.finish("ok", page["solver_result"].clone());
    Ok(obs)
}

fn record_result(obs: &Observation, page: &mut Value) -> Result<(), String> {
    let mut lines = obs.output.lines();
    let answer = lines.next().unwrap_or_default();
    let verdict = match answer {
        "unsat" => "Z3 thinks the goal follows",
        "sat" => "Z3 thinks the goal can fail",
        "unknown" => "Z3 could not decide",
        _ => return Err("Unexpected response from the worker".into()),
    };
    let reason = if answer == "unknown" {
        lines
            .find_map(|line| line.strip_prefix(":reason-unknown "))
            .filter(|s| !s.is_empty())
    } else {
        None
    };
    page["solver"] = json!(verdict);
    page["solver_result"] = json!({"answer": answer, "reason_unknown": reason});
    page["statistics"] = json!(obs.output);
    Ok(())
}
