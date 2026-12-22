//! Parse and check one Caffeine source text; describe the outcome as JSON.

use caffeine_kernel::{Report, syntax::Error};
use serde_json::{Value, json};

pub fn check_source(source: &str) -> String {
    let outcome = caffeine_front::parser::parse(source)
        .and_then(|doc| caffeine_kernel::check(&doc.decls, None));
    match outcome {
        Ok(reports) => checked(&reports),
        Err(err) => rejected(&err),
    }
    .to_string()
}

fn checked(reports: &[Report]) -> Value {
    let theorems: Vec<Value> = reports
        .iter()
        .map(|report| json!({ "name": report.name, "statement": report.statement }))
        .collect();
    let summary = match theorems.len() {
        1 => "1 theorem checked".to_owned(),
        count => format!("{count} theorems checked"),
    };
    json!({ "checked": true, "status": "checked", "summary": summary, "theorems": theorems, "error": null })
}

fn rejected(err: &Error) -> Value {
    // The kernel reports an unproved goal as an error whose text says so.
    let status = if err.message.contains("open goal") {
        "open"
    } else {
        "input-error"
    };
    json!({
        "checked": false,
        "status": status,
        "summary": format!("{}:{}: {}", err.pos.line, err.pos.column, err.message),
        "theorems": [],
        "error": {
            "line": err.pos.line,
            "column": err.pos.column,
            "message": err.message,
        },
    })
}
