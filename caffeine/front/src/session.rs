//! Local replay is authoritative. Solver data and proposed edits are disposable.
mod arithmetic;
mod inspection;
mod suggestions;
use inspection::Inspection;
mod automatic;
mod captures;
mod encode;
mod forward;
mod hints;
mod observations;
pub(crate) use observations::{queue_label, render as render_events};
mod pattern;
mod progress;
mod query;
mod recursive;
mod stages;
#[cfg(test)]
mod tests;

use crate::parser::{self, Document};
use crate::trace::Trace;
use caffeine_discovery::{Observation, solve_close};
use caffeine_kernel::{CloseCase, check, check_detailed, close_cases};
use serde_json::{Value, json};

pub use stages::{Options, Stage, search};

pub(crate) type Solver<'a> = dyn FnMut(String) -> Result<Observation, String> + 'a;

fn parse(source: &str) -> Result<Document, String> {
    parser::parse(source).map_err(|e| super::diagnostic("input", source, e))
}

pub fn run(source: &str, suggest: bool) -> Result<Value, String> {
    run_with_solver(source, suggest, solve_close)
}

/// Inspect source and optionally use one solver observation per reached open goal.
/// The callback receives the exact SMT query. Every proposed edit is checked
/// independently against the source before it is returned.
pub fn run_with_solver(
    source: &str,
    suggest: bool,
    mut solver: impl FnMut(String) -> Result<Observation, String>,
) -> Result<Value, String> {
    evaluate(source, None, suggest, 1_000_000, &mut solver)
}

pub(crate) fn profiled(
    source: &str,
    trace: &Trace,
    solver: &mut Solver<'_>,
) -> Result<Value, String> {
    inspect(source, None, true, 1_000_000, solver, trace)
}

fn observe(
    q: &query::Query,
    page: &mut Value,
    solver: &mut Solver<'_>,
    trace: &Trace,
) -> Result<Observation, String> {
    let obs = call_solver(q.script.clone(), page, solver, trace)?;
    let step = trace.start(
        "observation",
        json!({"events":obs.events.len(),"snapshots":obs.assertions.len()}),
    );
    let result = describe(&obs, page, &q.origins);
    step.finish(
        if result.is_ok() { "ok" } else { "rejected" },
        json!({"error":result.as_ref().err()}),
    );
    result?;
    Ok(obs)
}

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
    if let Err(error) = record_result(&obs, page, Subject::Goal) {
        step.finish("rejected", json!({"error":error}));
        return Err(error);
    }
    step.finish("ok", page["solver_result"].clone());
    Ok(obs)
}

pub(crate) enum Subject {
    Goal,
    Inspection,
}

pub(crate) fn record_result(
    obs: &Observation,
    page: &mut Value,
    subject: Subject,
) -> Result<(), String> {
    let mut lines = obs.output.lines();
    let answer = lines.next().unwrap_or_default();
    let verdict = match (subject, answer) {
        (Subject::Goal, "unsat") => "Z3 thinks the goal follows",
        (Subject::Goal, "sat") => "Z3 thinks the goal can fail",
        (Subject::Inspection, "unsat") => "Z3 reports unsatisfiable assertions",
        (Subject::Inspection, "sat") => "Z3 reports satisfiable assertions",
        (_, "unknown") => "Z3 could not decide",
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

pub(crate) fn describe(
    obs: &Observation,
    page: &mut Value,
    origins: &[String],
) -> Result<(), String> {
    page["typed_events"] = Value::Array(observations::typed_events(&obs.events));
    let (kinds, descriptions) = observations::render(&obs.events);
    page["events"] = json!(obs.events);
    page["event_kinds"] = json!(kinds);
    page["observations"] = json!(descriptions);
    page["snapshots"] = json!(captures::snapshots(&obs.assertions, origins)?);
    Ok(())
}

fn evaluate(
    source: &str,
    selected: Option<&str>,
    suggest: bool,
    limit: u32,
    solver: &mut Solver<'_>,
) -> Result<Value, String> {
    let trace = Trace::default();
    let mut reply = inspect(source, selected, suggest, limit, solver, &trace)?;
    trace.attach(&mut reply);
    Ok(reply)
}

fn inspect(
    source: &str,
    selected: Option<&str>,
    suggest: bool,
    limit: u32,
    solver: &mut Solver<'_>,
    trace: &Trace,
) -> Result<Value, String> {
    let step = trace.start("parse", json!({"bytes":source.len()}));
    let parsed = parse(source);
    step.finish(
        if parsed.is_ok() { "ok" } else { "rejected" },
        json!({"error":parsed.as_ref().err()}),
    );
    let doc = parsed?;
    let step = trace.start("submitted_replay", json!({"selected":selected}));
    let status = check_detailed(&doc.decls, selected);
    let summary = match &status {
        Ok(reports) => format!(
            "{} independently",
            crate::diagnostics::checked_summary(reports.len())
        ),
        Err(e) => e.error().message.clone(),
    };
    let (state, diagnostic) = status
        .as_ref()
        .err()
        .map(crate::diagnostics::failure_fields)
        .unwrap_or(("checked", Value::Null));
    step.finish(state, json!({"summary":summary}));
    let mut inspection = Inspection::new(&doc, source, limit, suggest, trace);
    if let Err(error) = inspection.visit(selected, &summary, solver) {
        trace.interrupted(inspection.into_pages());
        return Err(error);
    }
    let (pages, proposal) = inspection.finish(source, selected)?;
    let mut result = json!({
        "checked":status.is_ok(),"status":state,"diagnostic":diagnostic,
        "summary":summary,"cases":pages,"proposal":proposal,
    });
    trace.submitted();
    crate::assumptions::attach(&doc, &mut result, trace);
    Ok(result)
}
