#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::{Value, json};

fn run(source: &str, events: &[&str]) -> Value {
    let mut calls = 0;
    let raw = suggest_steps_source(source, |_| {
        calls += 1;
        Ok(Observation {
            output: "unsat\n".into(),
            events: events.iter().map(|s| s.to_string()).collect(),
            ..Default::default()
        })
    });
    assert_eq!(calls, 1);
    let r: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(r["checked"], false);
    if let Some(proposal) = r["proposal"].as_str() {
        let checked: Value = serde_json::from_str(&check_source(proposal, 0)).unwrap();
        assert_eq!(checked["checked"], true, "{proposal}");
    }
    r
}

#[test]
fn reverse_needs_a_real_denial_and_an_offered_instance() {
    let source = "sort T predicate P(T) predicate Q(T)
        postulate spec pq(x:T) { P(x) implies Q(x) }
        spec reverse(a:T) { not Q(a) implies not P(a) }
        proof reverse { allow pq\nclose }";
    let events = ["requested (r0 v0)"];
    let reply = run(source, &events);
    assert_eq!(reply["lines"][1]["text"], "not P(a) by pq(a)");
    assert_eq!(reply["lines"][1]["observed"]["event"], 0);
    assert_eq!(reply["cases"][0]["unused_allows"], json!([]));
    assert!(run(source, &[])["proposal"].is_null());
    for bad in [
        source.replace("not Q(a)", "Q(a)"),
        source.replace("allow pq", ""),
    ] {
        assert!(run(&bad, &events)["proposal"].is_null());
    }
}

#[test]
fn clash_uses_both_rows_even_when_the_negative_is_derived() {
    let src = "predicate P() postulate spec yes { P() } postulate spec no { not P() }
        spec trial { false } proof trial { allow yes, no\nclose }";
    let r = run(src, &[]);
    assert_eq!(
        r["cases"][0]["lines"],
        json!(["P() by yes()", "not P() by no()", "false by lnc(P())"])
    );
    assert!(r["lines"][2]["observed"].is_null());
    for name in ["yes", "no"] {
        assert!(run(&src.replace("yes, no", name), &[])["proposal"].is_null());
    }
}

#[test]
fn rewrite_requires_the_equivalence_and_the_unchanged_context() {
    let src = "predicate P() predicate Q() predicate R()
        postulate spec pair { P() iff Q() }
        postulate spec either { P() or R() }
        spec trial { Q() or R() } proof trial { allow pair, either\nclose }";
    let r = run(src, &[]);
    assert_eq!(r["lines"][2]["text"], "Q() or R() by P() iff Q()");
    assert!(r["lines"][2]["observed"].is_null());
    assert_eq!(r["cases"][0]["unused_allows"], json!([]));
    let local = src.replace(
        "allow pair, either",
        "P() iff Q() by pair()\nP() or R() by either()",
    );
    assert_eq!(
        run(&local, &[])["cases"][0]["lines"],
        json!(["Q() or R() by P() iff Q()"])
    );
    for bad in [
        src.replace("pair, either", "either"),
        src.replace("Q() or R()", "Q() or P()"),
    ] {
        assert!(run(&bad, &[])["proposal"].is_null());
    }
}

#[test]
fn optional_rewrite_never_displaces_a_forward_proof_with_different_grouping() {
    let src = "predicate D() predicate P() predicate Q() predicate R() predicate S() predicate T()
        postulate spec finish { D() implies ((S() and T()) or R()) }
        postulate spec mismatch { (P() and (Q() and T())) or R() }
        postulate spec grouped { ((P() and Q()) and T()) or R() }
        postulate spec eq { (P() and Q()) iff S() }
        postulate spec seed { D() }
        spec trial { (S() and T()) or R() }
        proof trial { allow finish, mismatch, grouped, eq, seed\nclose }";
    let r = run(src, &[]);
    assert_eq!(r["lines"][1]["reason"], "by finish()", "{r}");
    let bad = run(&src.replace(", seed\n", "\n"), &[]);
    assert!(bad["proposal"].is_null());
    assert!(!bad["error"].as_str().unwrap().contains("replay"));
}
