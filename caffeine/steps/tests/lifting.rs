#![forbid(unsafe_code)]
use caffeine_steps::check_source;
use serde_json::{Value, json};

const LIFT: &str = include_str!("../../examples/steps/lifting.caf");
fn at(source: &str, needle: &str) -> Value {
    serde_json::from_str(&check_source(source, source.rfind(needle).unwrap())).unwrap()
}
fn check(source: &str) -> Value {
    at(source, "close")
}

#[test]
fn later_root_proof_substitutes_at_demand_without_replaying_prior_lines() {
    let reply = check(LIFT);
    assert_eq!(reply["checked"], true, "{reply}");
    let r = reply["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(r["scope"], 0);
    assert_eq!(r["support"], json!([]));
    assert_eq!(r["sources"], json!([2, 3]));
    assert_eq!(check(&LIFT.replace("P() by seed()", ""))["status"], "open");
    let late = LIFT
        .replace("    P() by seed()\n", "")
        .replace("close", "P() by seed()\n    close");
    // The line was already valid under P. The later seed meets the root goal
    // at close but never moves that earlier placement.
    let lifted = check(&late);
    assert_eq!(lifted["checked"], true);
    assert_eq!(lifted["scope"]["tree"]["facts"][3]["scope"], 1);
    let premature = late.replace("    assume P()\n", "");
    assert_eq!(check(&premature)["status"], "open");
    let goal = LIFT
        .replace("lifting { R()", "lifting { Q()")
        .replace("R() by finish()", "");
    assert_eq!(
        at(&goal, "P() by seed()")["scope"]["tree"]["goals"][0]["met"],
        false
    );
    assert_eq!(check(&goal)["checked"], true);
    assert_eq!(check(&goal)["scope"]["tree"]["goals"][0]["met"], true);
}

#[test]
fn cycles_without_a_seed_stay_open() {
    let source = "predicate P() predicate Q()
    postulate spec pq { P() implies Q() }
    postulate spec qp { Q() implies P() }
    spec t { P() } proof t {
      P() implies Q() by pq()
      Q() implies P() by qp()
      assume P()
      assume Q()
      close }";
    assert_eq!(check(source)["status"], "open");
}

#[test]
fn a_chain_of_lifts_needs_all_the_independent_proofs() {
    let source = "predicate P() predicate Q() predicate R()
    postulate spec qr { Q() implies R() }
    postulate spec pq { P() implies Q() }
    postulate spec seed { P() }
    spec t { R() } proof t {
      Q() implies R() by qr()
      P() implies Q() by pq()
      assume Q()
      assume P()
      P() by seed()
      close }";
    assert_eq!(check(source)["checked"], true);
    assert_eq!(
        check(&source.replace("P() by seed()", ""))["checked"],
        false
    );
}

#[test]
fn transporting_an_equation_requires_its_support_at_the_use() {
    let source = "sort A predicate P(A) predicate Q(A) function f(A) -> A
    postulate spec eq(x:A) { P(x) implies f(x) = x }
    postulate spec seed(x:A) { P(x) }
    postulate spec q(x:A) { Q(x) }
    spec t(x:A) { Q(f(x)) } proof t {
      P(x) implies f(x) = x by eq(x)
      assume P(x)
      Q(x) by q(x)
      P(x) by seed(x)
      Q(f(x)) by f(x) = x
      close }";
    let reply = check(source);
    assert_eq!(reply["checked"], true, "{reply}");
    let row = reply["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(row["scope"], 0);
    assert_eq!(row["support"], json!([]));
    assert_eq!(row["sources"], json!([3, 2, 4]));
    assert_eq!(
        check(&source.replace("P(x) by seed(x)", ""))["status"],
        "open"
    );
}

#[test]
fn a_local_citation_lifts_only_with_its_condition() {
    let source = "predicate P() predicate A() predicate B()
    postulate spec rule { P() implies (A() implies B()) }
    postulate spec p { P() }
    postulate spec a { A() }
    spec t { B() } proof t {
        P() implies (A() implies B()) by rule()
        assume P()
        P() by p()
        A() by a()
        B() by A() implies B()
        close }";
    let reply = check(source);
    assert_eq!(reply["checked"], true, "{reply}");
    let row = reply["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(row["scope"], 0);
    assert_eq!(row["support"], json!([]));
    assert_eq!(row["sources"], json!([4, 2, 3]));
    assert_eq!(check(&source.replace("P() by p()", ""))["status"], "open");
}
