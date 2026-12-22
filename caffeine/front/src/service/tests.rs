use super::*;

const TWICE: &str = include_str!("../../../examples/twice.caf");
const OPEN: &str = include_str!("../../../examples/twice.open.caf");

fn check(text: &str) -> Value {
    serde_json::from_str(&check_source(text)).unwrap()
}

#[test]
fn reply_matches_the_submitted_text() {
    let accepted = check(TWICE);
    assert_eq!(accepted["checked"], true);
    assert_eq!(accepted["theorems"][0]["name"], "twice");
    let open = check(&TWICE.replace("    use step(f(a))\n", ""));
    assert_eq!(open["checked"], false);
    assert_eq!(open["status"], "open");
    assert_eq!(open["error"]["theorem"], "twice");
    let assignment = &open["error"]["assignment"];
    assert_eq!(assignment["truncated"], false);
    assert!(
        assignment["values"]
            .as_array()
            .unwrap()
            .contains(&json!({"term": "P(f(f(a)))", "value": false}))
    );
}

#[test]
fn kind_is_independent_of_message_text() {
    let diagnostic = caffeine_kernel::syntax::Pos::default().error("open goal");
    let rejected = rejected(CheckFailure::Rejected(diagnostic));
    assert_eq!(rejected["status"], "input-error");
    assert_eq!(check("?")["status"], "input-error");
    let invalid = suggest_source("?", |_| panic!("invalid input reached the solver"));
    let reply: Value = serde_json::from_str(&invalid).unwrap();
    assert_eq!(reply["checked"], false);
    assert!(reply["error"].is_string());
}

#[test]
fn host_failure_cannot_close_the_document() {
    let answer = suggest_source(OPEN, |_| Err("worker stopped".into()));
    let reply: Value = serde_json::from_str(&answer).unwrap();
    assert_eq!(reply["cases"][0]["notes"][0], "worker stopped");
    assert_eq!(reply["solver_failed"], true);
    assert_eq!(reply["checked"], false);
    assert_eq!(reply["proposal"], Value::Null);
}
