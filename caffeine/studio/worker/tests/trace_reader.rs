//! The interface's reader of the record of a run, built here because the
//! interface itself builds only for the browser. The reader is the
//! interface's own file, and the language's own record of a search for
//! measures is put to it.

#[allow(dead_code)]
#[path = "../../ui/src/focus.rs"]
mod focus;
#[allow(dead_code)]
#[path = "../../ui/src/trace.rs"]
mod trace;

use caffeine_front::service::termination_source;
use serde_json::{Value, json};
use trace::{Fate, Trace};

const SWAP_OPEN: &str = include_str!("../../../examples/swap.open.caf");

fn searched() -> Trace {
    let reply: Value = serde_json::from_str(&termination_source(SWAP_OPEN)).unwrap();
    serde_json::from_value(reply["trace"].clone()).unwrap()
}

#[test]
fn a_search_for_measures_lists_each_family_it_tried_under_the_search() {
    let trace = searched();
    let rows = trace.rows();
    assert_eq!(rows.len(), trace.steps.len());
    let search = (trace.steps.iter()).position(|step| step.kind == "measure_search");
    let search = search.unwrap();
    assert!(rows[search].parent);
    let families: Vec<_> = (rows.iter())
        .filter(|row| trace.steps[row.step].kind == "measure_family")
        .collect();
    assert!(families.len() > 1, "{}", families.len());
    for family in &families {
        assert_eq!(family.depth, rows[search].depth + 1);
        assert!(trace.within(family.step, search));
    }
    let fates = families.iter().map(|row| trace.steps[row.step].fate());
    assert!(fates.clone().any(|fate| fate == Fate::Failed));
    assert!(fates.clone().any(|fate| fate == Fate::Plain));
}

#[test]
fn the_totals_count_every_step_and_only_the_time_of_the_outermost() {
    let trace = searched();
    let totals = trace.totals();
    assert_eq!(totals.steps, trace.steps.len());
    assert_eq!(totals.solver_calls, 0);
    let outermost = trace.steps.iter().filter(|step| step.parent.is_none());
    let time: u64 = outermost.filter_map(|step| step.cost.elapsed_us).sum();
    assert_eq!(totals.top_level_us, time);
    let nested: u64 = (trace.steps.iter())
        .filter_map(|step| step.cost.elapsed_us)
        .sum();
    assert!(totals.top_level_us <= nested);
}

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
