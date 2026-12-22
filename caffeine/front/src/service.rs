//! Host-independent replies for editing and discovery. Only the submitted
//! document's kernel result sets `checked`. A proposal is separate source.
#[cfg(test)]
mod tests;

use crate::{parser, session};
use caffeine_discovery::Observation;
use caffeine_kernel::{CheckFailure, GroundAssignment, Report, check_detailed};
use serde_json::{Value, json};

/// A JSON document check. Locations are one-based, as in kernel diagnostics.
pub fn check_source(source: &str) -> String {
    let doc = match parser::parse(source) {
        Ok(doc) => doc,
        Err(error) => return rejected(CheckFailure::Rejected(error)).to_string(),
    };
    let mut result = match check_detailed(&doc.decls, None) {
        Ok(reports) => checked(&reports),
        Err(failure) => rejected(failure),
    };
    crate::assumptions::attach(&doc, &mut result);
    result.to_string()
}

fn checked(reports: &[Report]) -> Value {
    let theorems: Vec<_> = reports
        .iter()
        .map(|report| json!({"name": report.name, "statement": report.statement}))
        .collect();
    let summary = match theorems.len() {
        1 => "1 theorem checked".to_owned(),
        count => format!("{count} theorems checked"),
    };
    json!({
        "checked": true, "status": "checked", "summary": summary,
        "theorems": theorems, "error": null,
    })
}

fn assignment(sample: &GroundAssignment) -> Value {
    let values: Vec<_> = sample
        .values
        .iter()
        .map(|item| json!({"term": item.term, "value": item.value}))
        .collect();
    json!({
        "values": values, "partial_datatypes": sample.partial_datatypes,
        "truncated": sample.truncated,
    })
}

fn rejected(failure: CheckFailure) -> Value {
    let err = failure.error();
    let mut diagnostic = json!({
        "line": err.pos.line, "column": err.pos.column, "message": err.message,
    });
    let status = match &failure {
        CheckFailure::Rejected(_) => "input-error",
        CheckFailure::Open(goal) => {
            diagnostic["theorem"] = json!(goal.theorem);
            diagnostic["case"] = json!(goal.case);
            diagnostic["assignment"] = goal.assignment.as_ref().map_or(Value::Null, assignment);
            "open"
        }
    };
    json!({
        "checked": false, "status": status, "theorems": [], "error": diagnostic,
        "summary": format!("{}:{}: {}", err.pos.line, err.pos.column, err.message),
    })
}

/// The same session JSON as native discovery, including every case and
/// an optional rechecked proposal. Per-query failures stay in case notes.
pub fn suggest_source(
    source: &str,
    mut solve: impl FnMut(String) -> Result<Observation, String>,
) -> String {
    let mut failed = false;
    let mut reply = session::run_with_solver(source, true, |script| {
        solve(script).inspect_err(|_| failed = true)
    })
    .unwrap_or_else(|error| {
        json!({
            "checked": false, "cases": [], "proposal": null, "error": error,
        })
    });
    // A browser host must discard a poisoned solver module. A normal
    // unknown result or an insufficient set of hints is not a host failure.
    reply["solver_failed"] = json!(failed);
    reply.to_string()
}

/// Return typed call comparisons and editable decrease proposals. This
/// operation never runs discovery or certifies a proposed proof.
pub fn termination_source(source: &str) -> String {
    match parser::parse(source) {
        Err(e) => json!({"error":{"line":e.pos.line,"column":e.pos.column,"message":e.message}}),
        Ok(doc) => {
            let mut value = json!({"error":null});
            crate::termination::attach(&doc, &mut value, true);
            value
        }
    }
    .to_string()
}

/// Describe an existing worker trace for inspection without running a
/// solver or assigning any proof status.
pub fn describe_observation(obs: &Observation) -> Result<Value, String> {
    let mut reply = json!({});
    session::describe(obs, &mut reply, &[])?;
    Ok(reply)
}
