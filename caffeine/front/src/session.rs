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
mod pattern;
mod progress;
mod query;
mod recursive;
mod stages;
#[cfg(test)]
mod tests;

use crate::parser::{self, Document};
use caffeine_discovery::{Observation, solve_close};
use caffeine_kernel::{CloseCase, check, check_detailed, close_cases};
use serde_json::{Value, json};

pub use stages::{Options, Stage, search};

type Solver<'a> = dyn FnMut(String) -> Result<Observation, String> + 'a;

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

fn observe(
    q: &query::Query,
    page: &mut Value,
    solver: &mut Solver<'_>,
) -> Result<Observation, String> {
    let obs = solver(q.script.clone())?;
    record_result(&obs, page, Subject::Goal)?;
    describe(&obs, page, &q.origins)?;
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
    let doc = parse(source)?;
    let status = check_detailed(&doc.decls, selected);
    let summary = match &status {
        Ok(reports) => format!(
            "{} independently",
            crate::diagnostics::checked_summary(reports.len())
        ),
        Err(e) => e.error().message.clone(),
    };
    let mut inspection = Inspection::new(&doc, source, limit, suggest);
    inspection.visit(selected, &summary, solver)?;
    let (pages, proposal) = inspection.finish(source, selected)?;
    let (state, diagnostic) = status
        .as_ref()
        .err()
        .map(crate::diagnostics::failure_fields)
        .unwrap_or(("checked", Value::Null));
    let mut result = json!({
        "checked":status.is_ok(),"status":state,"diagnostic":diagnostic,
        "summary":summary,"cases":pages,"proposal":proposal,
    });
    crate::assumptions::attach(&doc, &mut result);
    Ok(result)
}
