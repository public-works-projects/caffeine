//! Host-independent replies for editing and discovery. Only the submitted
//! document's kernel result sets `checked`. A proposal is separate source.
mod definedness;
mod scope;
mod steps;
pub use steps::suggest_steps_source;
#[cfg(test)]
mod tests;

pub use definedness::definedness_source;
pub use scope::scope_source;

use crate::{diagnostics::failure_fields, parser, session, trace::Trace};
use caffeine_discovery::Observation;
use caffeine_kernel::{CheckFailure, Report, check_detailed};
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
    crate::assumptions::attach(&doc, &mut result, &Trace::disabled());
    result.to_string()
}

fn checked(reports: &[Report]) -> Value {
    let specs: Vec<_> = reports
        .iter()
        .map(|report| json!({"name": report.name, "statement": report.statement}))
        .collect();
    let summary = crate::diagnostics::checked_summary(specs.len());
    json!({
        "checked": true, "status": "checked", "summary": summary,
        "specs": specs, "error": null,
    })
}

fn rejected(failure: CheckFailure) -> Value {
    let err = failure.error();
    let (status, diagnostic) = failure_fields(&failure);
    json!({
        "checked": false, "status": status, "specs": [], "error": diagnostic,
        "summary": format!("{}:{}: {}", err.pos.line, err.pos.column, err.message),
    })
}

/// The same session JSON as native discovery, including every case and
/// an optional rechecked proposal. The structured diagnostic always describes
/// the submitted file. A session failure also retains its original error text.
pub fn suggest_source(
    source: &str,
    mut solve: impl FnMut(String) -> Result<Observation, String>,
) -> String {
    let mut failed = false;
    let trace = Trace::default();
    let mut reply = session::profiled(source, &trace, &mut |script| {
        solve(script).inspect_err(|_| failed = true)
    })
    .unwrap_or_else(|error| {
        // Inspection can fail on a tentatively edited prefix. Obtain the
        // original source location directly rather than decoding error text.
        let failure = parser::parse(source)
            .map_err(CheckFailure::Rejected)
            .and_then(|doc| check_detailed(&doc.decls, None))
            .err();
        let (status, diagnostic) = failure
            .as_ref()
            .map(failure_fields)
            .unwrap_or(("session-error", Value::Null));
        json!({
            "checked": false, "cases": [], "proposal": null, "error": error,
            "status":status, "diagnostic":diagnostic,
        })
    });
    // A browser host must discard a poisoned solver module. A normal
    // unknown result or an insufficient set of hints is not a host failure.
    trace.attach(&mut reply);
    reply["solver_failed"] = json!(failed);
    reply.to_string()
}

/// Return typed call comparisons and editable decrease proposals. This
/// operation checks the combined edit separately and never runs discovery.
pub fn termination_source(source: &str) -> String {
    let trace = Trace::default();
    let step = trace.start("parse", json!({"bytes":source.len()}));
    let parsed = parser::parse(source);
    step.finish(if parsed.is_ok() { "ok" } else { "rejected" }, Value::Null);
    let mut reply = match parsed {
        Err(e) => json!({
            "error":{"line":e.pos.line,"column":e.pos.column,"message":e.message},
            "edited":null,"edited_checked":null,"edited_status":null,"groups":[]
        }),
        Ok(doc) => {
            let mut value = json!({"error":null});
            crate::termination::attach_source(&doc, source, &mut value, &trace);
            value
        }
    };
    trace.attach(&mut reply);
    reply.to_string()
}

/// Describe an existing worker trace for inspection without running a
/// solver or assigning any proof status.
pub fn describe_observation(obs: &Observation) -> Result<Value, String> {
    let mut reply = json!({});
    session::describe(obs, &mut reply, &[])?;
    Ok(reply)
}

/// Run only the bundled sort-specialization example. The source language
/// cannot express this query. Its case is for inspection and has no proof.
pub fn specialization_example(
    mut solve: impl FnMut(String) -> Result<Observation, String>,
) -> Result<String, String> {
    let script = include_str!("../../examples/specialization.smt2");
    let observation = solve(format!("; caffeine-close\n{script}"))?;
    let mut page = describe_observation(&observation)?;
    session::record_result(&observation, &mut page, session::Subject::Inspection)?;
    page["theorem"] = json!("specialization");
    page["name"] = json!("Inspection");
    page["checked"] = json!(false);
    page["smt"] = json!(script);
    page["notes"] = json!(["This solver example uses sort parameters and is read-only."]);
    Ok(json!({
        "status": "inspection", "checked": false, "proposal": null, "cases": [page]
    })
    .to_string())
}
