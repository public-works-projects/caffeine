#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use serde_json::Value;

#[test]
fn iff_uses_boolean_equality_and_renders_iff_in_the_source_readout() {
    let source = "predicate P()\npredicate Q()\npostulate spec pair { iff(P(), Q()) }\n\
        spec trial { P() iff Q() }\nproof trial { allow pair\nclose }";
    let raw = suggest_steps_source(source, |smt| {
        assert!(smt.contains("(assert (= s0 s1))\n"), "{smt}");
        assert!(smt.contains("(assert (not (= s0 s1)))\n"), "{smt}");
        Ok(Observation {
            output: "unsat\n".into(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    let page = &reply["cases"][0];
    assert!(page["query"].as_str().unwrap().contains("P() iff Q()"));
    assert_eq!(reply["lines"][0]["text"], "P() iff Q() by pair()");
    assert!(reply["proposal"].is_string(), "{reply}");
}

#[test]
fn projection_does_not_duplicate_a_checked_whole_iff_in_the_query() {
    let source = "predicate P() predicate Q() predicate R()
        postulate spec pair { P() iff Q() }
        spec trial { R() } proof trial { allow pair\nP() iff Q() by pair()\nclose }";
    let raw = suggest_steps_source(source, |smt| {
        assert_eq!(smt.matches("(assert (= s0 s1))").count(), 2, "{smt}");
        assert!(!smt.contains("(=>"));
        Ok(Observation {
            output: "sat\n".into(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    let page = &reply["cases"][0];
    assert_eq!(
        page["query"]
            .as_str()
            .unwrap()
            .matches("P() iff Q() by pair()")
            .count(),
        1
    );
    assert!(reply["proposal"].is_null(), "{reply}");
}
