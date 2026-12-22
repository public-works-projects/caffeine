#![forbid(unsafe_code)]

use caffeine_front::service::{check_source, scope_source};
use serde_json::{Value, json};

const SEGMENTS: &str = include_str!("../../examples/segments.caf");
const ARITHMETIC: &str = include_str!("../../examples/arithmetic.caf");

fn at(source: &str, offset: usize) -> Value {
    serde_json::from_str(&scope_source(source, offset)).unwrap()
}

fn scope_at(source: &str, offset: usize) -> Value {
    let reply = at(source, offset);
    assert_eq!(reply["status"], "scope", "{reply}");
    reply
}

fn before(source: &str, marker: &str) -> Value {
    scope_at(source, source.find(marker).unwrap())
}

fn after(source: &str, marker: &str) -> Value {
    scope_at(source, source.find(marker).unwrap() + marker.len())
}

fn span(start: usize, text: &str) -> Value {
    json!({"start": start, "end": start + text.len()})
}

fn no_error_span(reply: &Value) {
    assert_eq!(reply.get("error_span"), Some(&Value::Null), "{reply}");
}

#[test]
fn use_details_keep_the_authored_family_and_nested_argument_spelling() {
    const AGREEMENT: &str = include_str!("../../examples/evalAgree.caf");
    let applied = "use eval(   VarRef( v ) ,   s  )";
    let source = AGREEMENT.replacen("use eval(VarRef(v), s)", applied, 1);
    let scope = after(&source, applied);
    let facts = scope["facts"].as_array().unwrap();
    let application = facts.iter().find(|fact| fact["kind"] == "use").unwrap();
    assert_eq!(scope["path"], json!(["VarRef"]));
    assert_eq!(application["use_name"], "eval", "{scope}");
    assert_eq!(application["arguments"], json!(["VarRef( v )", "s"]));
    assert_eq!(
        application["span"],
        span(source.find(applied).unwrap(), applied)
    );
    no_error_span(&scope);

    let zero_args = "spec fact { true }
postulate fact
spec result { true }
proof result {
    use fact
    close
}";
    let scope = after(zero_args, "use fact");
    assert_eq!(scope["facts"][0]["use_name"], "fact", "{scope}");
    assert_eq!(scope["facts"][0]["arguments"], json!([]), "{scope}");
}

#[test]
fn segments_preserve_checked_facts_and_restart_search_after_the_dot() {
    let checked: Value = serde_json::from_str(&check_source(SEGMENTS)).unwrap();
    assert_eq!(checked["status"], "checked", "{checked}");
    let statement = "close P(f(a))";
    let entry = before(SEGMENTS, statement);
    assert_eq!(
        entry["goals"][0],
        json!({"kind":"statement", "text":"P(f(a))", "check_index":0})
    );
    assert_eq!(entry["goals"][1]["text"], "P(f(f(a)))");
    assert_eq!(entry["facts"][1]["use_name"], "step");
    assert_eq!(entry["facts"][1]["arguments"], json!(["a"]));
    assert_eq!(
        entry["allows"][0]["span"],
        span(SEGMENTS.find("allow step").unwrap(), "allow step")
    );

    let statement_end = after(SEGMENTS, statement);
    assert_eq!(
        statement_end["goals"],
        json!([{"kind":"goal", "text":"P(f(f(a)))"}])
    );
    let checked_fact = &statement_end["facts"][2];
    assert_eq!(checked_fact["kind"], "statement");
    assert_eq!(
        checked_fact["span"],
        span(SEGMENTS.find(statement).unwrap(), statement)
    );

    let cleared = after(SEGMENTS, "\n    .");
    assert_eq!(cleared["allows"], json!([]));
    assert_eq!(cleared["facts"], statement_end["facts"]);
    let reapplied = after(SEGMENTS, "use step(f(a))");
    assert_eq!(
        reapplied["allows"],
        json!([{"name":"step", "span":span(SEGMENTS.rfind("allow step").unwrap(), "allow step")} ])
    );
    assert_eq!(reapplied["facts"][3]["use_name"], "step");
    assert_eq!(reapplied["facts"][3]["arguments"], json!(["f(a)"]));
}

#[test]
fn a_bare_close_keeps_its_goal_until_the_token_ends() {
    let close = SEGMENTS.rfind("close").unwrap();
    for offset in [close, close + "close".len() - 1] {
        let pending = scope_at(SEGMENTS, offset);
        assert_eq!(pending["goals"][0]["text"], "P(f(f(a)))", "{pending}");
        no_error_span(&pending);
    }
    let passed = scope_at(SEGMENTS, close + "close".len());
    assert_eq!(passed["goals"], json!([]), "{passed}");
    no_error_span(&passed);
}

#[test]
fn weighted_keeps_its_private_arithmetic_at_the_start_of_close() {
    let item = "arith working1: false by lin 1 @goal, 1 hx, 2 hy";
    let start = ARITHMETIC.find(item).unwrap();
    let close = start + item.len() + "\n    ".len();
    assert!(ARITHMETIC[close..].starts_with("close"));
    let scope = scope_at(ARITHMETIC, close);
    assert_eq!(scope["spec"], "weighted");
    let working = scope["facts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|fact| fact["label"] == "working1")
        .unwrap();
    assert_eq!(working["kind"], "arithmetic");
    assert_eq!(working["local_to_goal"], true);
    assert_eq!(working["span"], span(start, item));
    no_error_span(&scope);
}

#[test]
fn absent_failure_spans_are_explicit_for_outside_and_unavailable_replies() {
    let source = "spec α { true }\nproof α { close }";
    let outside = at(source, 0);
    assert_eq!(outside["status"], "outside");
    no_error_span(&outside);
    let split = at(source, source.find('α').unwrap() + 1);
    assert_eq!(split["status"], "unavailable");
    no_error_span(&split);
}

#[test]
fn a_step_failure_tracks_the_stopped_step_as_the_cursor_moves_past_it() {
    let source = "// λ is before the error span.
spec bound(x: Int) { x >= 0 }
postulate bound
spec result(x: Int) { x >= 1 }
proof result {
    use bound(x)
    arith broken: x >= 0 by lin 1 @2
    use bound(x + 1)
    close
}";
    let step = "arith broken: x >= 0 by lin 1 @2";
    no_error_span(&before(source, step));
    let expected = span(source.find(step).unwrap(), step);
    for state in [after(source, step), after(source, "use bound(x + 1)")] {
        assert!(state["error"].as_str().unwrap().contains("@2"));
        assert_eq!(state["error_span"], expected, "{state}");
    }
}

#[test]
fn a_stopped_prefix_claim_uses_the_prefix_span_even_inside_a_child() {
    let source = "// λ is before the error span.
predicate P(Int)
spec result(x: Int) { true }
proof result {
    close P(x)
    if P(x) { close } else { close }
}";
    let prefix = "close P(x)";
    let child = before(source, "close }");
    assert_eq!(child["path"], json!(["if"]));
    assert!(child["error"].is_string(), "{child}");
    assert_eq!(
        child["error_span"],
        span(source.find(prefix).unwrap(), prefix)
    );
}

#[test]
fn a_joined_cursor_preserves_the_failing_arms_bare_close_span() {
    let guarded = "// λ is before the error span.
predicate P(Int)
spec result(x: Int) { P(x) }
proof result {
    if P(x) { close } else { close }
}";
    let constructor = "// λ is before the error span.
data Side = Yes | No
spec result(s: Side) { s = Yes }
proof result {
    match s {
        Yes { close }
        No { close }
    }
}";
    for (source, arm) in [(guarded, "else"), (constructor, "No")] {
        let state = scope_at(source, source.rfind('}').unwrap());
        assert_eq!(state["path"], json!([]), "{state}");
        assert!(state["error"].as_str().unwrap().starts_with(arm), "{state}");
        assert_eq!(
            state["error_span"],
            span(source.rfind("close").unwrap(), "close"),
            "{state}"
        );
    }
}
