#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::{Value, json};

const NEVER: &str = "sort A
predicate P(A)
predicate Q(A)
postulate spec excl(x: A) { P(x) implies (Q(x) implies false) }
spec never(a: A) { not (P(a) and Q(a)) }
proof never {
    allow excl
    close
}";

fn observed_exclusion() -> Observation {
    Observation {
        output: "unsat\n".into(),
        events: vec!["requested (r0 v0)".into()],
        ..Default::default()
    }
}

#[test]
fn whole_exclusion_citation_keeps_the_authored_denial() {
    let raw = suggest_steps_source(NEVER, |smt| {
        assert!(
            smt.contains("(assert (forall ((v0 t0)) (! (=> (s0 v0) (=> (s1 v0) false)) :qid r0)))"),
            "{smt}"
        );
        assert!(
            smt.contains("(assert (not (not (and (s0 v0) (s1 v0)))))"),
            "{smt}"
        );
        Ok(observed_exclusion())
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    let page = &reply["cases"][0];
    let query = page["query"].as_str().unwrap();
    assert!(query.contains("P(x) implies (Q(x) implies false)"));
    assert!(query.contains("not (P(a) and Q(a))"));
    assert_eq!(page["lines"], json!(["not (P(a) and Q(a)) by excl(a)"]));
    assert_eq!(reply["lines"][0]["constructed"]["premises"], json!([]));
    let proposal = reply["proposal"].as_str().expect("checked whole citation");
    let checked: Value =
        serde_json::from_str(&check_source(proposal, proposal.rfind("close").unwrap())).unwrap();
    assert_eq!(checked["checked"], true, "{checked}");
    let facts = checked["scope"]["tree"]["facts"].as_array().unwrap();
    assert_eq!(facts.len(), 1);
    assert_eq!(facts[0]["formula"], "not (P(a) and Q(a))");
}

#[test]
fn a_request_for_exclusion_does_not_supply_a_different_denial() {
    let source = NEVER.replace("not (P(a) and Q(a))", "not (P(a) or Q(a))");
    let raw = suggest_steps_source(&source, |_| Ok(observed_exclusion()));
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(reply["status"], "open", "{reply}");
    assert!(reply["proposal"].is_null(), "{reply}");
    assert_eq!(reply["lines"], json!([]));
}
