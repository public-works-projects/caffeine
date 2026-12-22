//! Shared JSON for submitted source, independent of any proposed edit.
use caffeine_kernel::{CheckFailure, GroundAssignment};
use serde_json::{Value, json};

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

pub(crate) fn failure_fields(failure: &CheckFailure) -> (&'static str, Value) {
    let err = failure.error();
    let mut diagnostic = json!({
        "line": err.pos.line, "column": err.pos.column, "message": err.message,
    });
    let status = match failure {
        CheckFailure::Rejected(_) => "input-error",
        CheckFailure::Open(goal) => {
            diagnostic["theorem"] = json!(goal.theorem);
            diagnostic["case"] = json!(goal.case);
            diagnostic["assignment"] = goal.assignment.as_ref().map_or(Value::Null, assignment);
            "open"
        }
    };
    (status, diagnostic)
}

pub(crate) fn checked_summary(count: usize) -> String {
    match count {
        1 => "1 spec checked".to_owned(),
        _ => format!("{count} specs checked"),
    }
}
