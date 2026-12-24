//! The interface's reader of the record of a run, built here because the
//! interface itself builds only for the browser. The reader is the
//! interface's own file.

#[allow(dead_code)]
#[path = "../../ui/src/focus.rs"]
mod focus;
#[allow(dead_code)]
#[path = "../../ui/src/trace.rs"]
mod trace;

use serde_json::{Value, json};

#[test]
fn a_payload_that_was_left_out_says_how_much() {
    let left_out = json!({ "omitted_bytes": 9000 });
    assert_eq!(
        trace::payload(&left_out).as_deref(),
        Some("(9000 bytes omitted)")
    );
    assert_eq!(trace::payload(&Value::Null), None);
    assert_eq!(
        trace::payload(&json!({ "bytes": 3 })).as_deref(),
        Some(r#"{"bytes":3}"#)
    );
    assert_eq!(trace::milliseconds(51_900), "51.9 ms");
}

#[test]
fn a_whole_payload_is_a_row_for_each_key() {
    let value = serde_json::json!({
        "answer": "unsat",
        "reason_unknown": null,
        "checked": false,
        "lines": ["use step", "close"],
        "ranks": [0],
    });
    let rows = trace::fields(&value).unwrap();
    let row = |key: &str| rows.iter().find(|row| row.0 == key).unwrap().1.join("|");
    assert_eq!(row("answer"), "unsat");
    assert_eq!(row("reason_unknown"), "none");
    assert_eq!(row("checked"), "no");
    assert_eq!(row("lines"), "use step|close");
    assert_eq!(row("ranks"), "[0]");
    assert!(trace::fields(&serde_json::json!({"omitted_bytes": 9000})).is_none());
    assert!(trace::fields(&serde_json::json!("text")).is_none());
}
