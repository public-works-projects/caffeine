use super::{observe_arithmetic, read_arithmetic};
use serde_json::Value;

fn rewrite_events(source: &str, verdict: &str) -> (Value, Vec<Value>) {
    let observed = observe_arithmetic(source, verdict);
    let parsed = serde_json::from_str(&observed.assertions[0]).expect("parsed assertion snapshot");
    let events = read_arithmetic(&observed)
        .filter(|event| event["kind"] == "rewrite")
        .collect();
    (parsed, events)
}

fn pair(event: &Value) -> (&Value, &Value) {
    let terms = event["terms"].as_array().expect("typed rewrite terms");
    let [before, after, ..] = terms.as_slice() else {
        panic!("missing rewrite term: {event}");
    };
    assert_eq!(before[0], "app");
    assert_eq!(before[3], "Bool");
    assert_eq!(after[3], "Bool");
    assert_ne!(before, after);
    assert!(event.get("rows").is_none());
    assert!(event.get("conclusion").is_none());
    (before, after)
}

fn attributed_rewrite(source: &str, verdict: &str, origin: usize) -> Value {
    let (parsed, events) = rewrite_events(source, verdict);
    let [event] = events.as_slice() else {
        panic!("expected one whole assertion rewrite: {events:?}");
    };
    assert_eq!(event["assertion"], origin);
    let (before, after) = pair(event);
    assert_eq!(*before, parsed[origin]);
    after.clone()
}

#[test]
fn inconsistent_parity_rewrites_keep_the_exact_assertion_origin() {
    let prefix = "(declare-const x Int)\n(declare-const y Int)\n(assert (>= x 0))\n";
    for odd in ["(= (* 2 x) 1)", "(= (+ (* 2 x) (* 2 y)) 1)"] {
        let source = format!("{prefix}(assert {odd})\n");
        let after = attributed_rewrite(&source, "unsat", 1);
        assert_eq!(after[1], "false");
        assert_eq!(after[4], serde_json::json!([]));
    }
}

#[test]
fn a_negative_coefficient_rewrites_to_the_exact_weak_upper_bound() {
    let after = attributed_rewrite(
        "(declare-const x Int)\n(assert (>= (* (- 2) x) (- 3)))\n",
        "sat",
        0,
    );
    assert_eq!(after[1], "<=");
    assert_eq!(after[4][0][1], "x");
    assert_eq!(after[4][1][1], "1");
    assert_eq!(after[4][0][3], "Int");
    assert_eq!(after[4][1][3], "Int");
}

#[test]
fn arithmetic_rewrites_can_produce_true_or_an_equivalent_equality() {
    let prefix = "(declare-const x Int)\n";
    let after = attributed_rewrite(&format!("{prefix}(assert (= (* 2 x) (+ x x)))\n"), "sat", 0);
    assert_eq!(after[1], "true");
    assert_eq!(after[4], serde_json::json!([]));
    let after = attributed_rewrite(&format!("{prefix}(assert (= (* 2 x) 2))\n"), "sat", 0);
    assert_eq!(after[1], "=");
    let args = after[4].as_array().unwrap();
    for name in ["x", "1"] {
        assert!(args.iter().any(|arg| arg[1] == name), "{after}");
    }
}

#[test]
fn an_arithmetic_subterm_does_not_become_a_whole_assertion_event() {
    let (parsed, events) = rewrite_events(
        "(declare-const x Int)\n(declare-const flag Bool)\n(assert (or (= (* 2 x) 1) flag))\n",
        "sat",
    );
    assert_eq!(parsed[0][1], "or");
    assert!(events.is_empty(), "{events:?}");
}

#[test]
fn duplicate_parsed_assertions_leave_the_rewrite_visible_without_an_origin() {
    let (parsed, events) = rewrite_events(
        "(declare-const x Int)\n(assert (= (* 2 x) 1))\n(assert (= (* 2 x) 1))\n",
        "unsat",
    );
    assert_eq!(parsed.as_array().unwrap().len(), 2);
    assert_eq!(parsed[0], parsed[1]);
    assert!(!events.is_empty());
    for event in events {
        let (before, after) = pair(&event);
        assert_eq!(*before, parsed[0]);
        assert_eq!(after[1], "false");
        assert!(event.get("assertion").is_none(), "{event}");
    }
}
