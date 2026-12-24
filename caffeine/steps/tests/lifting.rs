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

const APPLY: &str = "Q() by P() implies Q()";
const SEED: &str = "P() by seed()";

#[test]
fn a_parent_fact_neither_folds_the_child_nor_supplies_its_consequent() {
    let implicit = LIFT.replace(&format!("    {APPLY}\n"), "");
    assert_eq!(
        implicit,
        include_str!("../../examples/steps/lifting.open.caf")
    );
    let doc = check(&implicit);
    assert_eq!(doc["status"], "open", "{doc}");
    assert_eq!(doc["error"]["message"], "Still need R() before close");
    let tree = &doc["scope"]["tree"];
    assert_eq!(tree["scopes"][1]["folded"], false);
    assert_eq!(tree["facts"][2]["scope"], 1);
    assert_eq!(tree["facts"][3]["scope"], 0);
    assert_eq!(tree["facts"][4]["scope"], 1);
    assert_eq!(tree["facts"][4]["support"], json!([1]));
    assert_eq!(tree["goals"][0]["met"], false);

    let goal = implicit
        .replace("lifting { R()", "lifting { Q()")
        .replace("R() by finish()", "");
    for cursor in [SEED, "close"] {
        assert_eq!(at(&goal, cursor)["scope"]["tree"]["goals"][0]["met"], false);
    }
    let late = implicit
        .replace(SEED, "")
        .replace("close", "P() by seed()\n    close");
    assert_eq!(check(&late)["status"], "open");
    let early = implicit
        .replace(SEED, "")
        .replace("assume P()", "P() by seed()\n    assume P()");
    assert_eq!(check(&early)["status"], "open");
}

#[test]
fn explicit_application_creates_a_separate_parent_occurrence() {
    let doc = check(LIFT);
    assert_eq!(doc["checked"], true, "{doc}");
    let facts = &doc["scope"]["tree"]["facts"];
    assert_eq!(facts[2]["formula"], "Q()");
    assert_eq!(facts[2]["scope"], 1);
    assert_eq!(facts[4]["formula"], "Q()");
    assert_eq!(facts[4]["scope"], 0);
    assert_eq!(facts[4]["sources"], json!([3, 0]));
    assert_eq!(facts[5]["support"], json!([]));
    assert_eq!(facts[5]["sources"], json!([4]));
    assert_eq!(check(&LIFT.replace(SEED, ""))["status"], "open");
    assert_eq!(check(&LIFT.replace("assume P()", ""))["checked"], true);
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
fn chained_implications_need_separate_applications() {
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
      Q() by P() implies Q()
      R() by Q() implies R()
      close }";
    assert_eq!(check(source)["checked"], true);
    for line in [SEED, APPLY, "R() by Q() implies R()"] {
        assert_eq!(check(&source.replace(line, ""))["status"], "open", "{line}");
    }
}

#[test]
fn an_equation_under_a_known_supposition_still_needs_an_application() {
    let source = "sort A predicate P(A) predicate Q(A) function f(A) -> A
    postulate spec eq(x:A) { P(x) implies f(x) = x }
    postulate spec seed(x:A) { P(x) }
    postulate spec q(x:A) { Q(x) }
    spec t(x:A) { Q(f(x)) } proof t {
      P(x) implies f(x) = x by eq(x)
      assume P(x)
      Q(x) by q(x)
      P(x) by seed(x)
      f(x) = x by P(x) implies f(x) = x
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
    assert_eq!(row["sources"], json!([3, 5]));
    for line in ["P(x) by seed(x)", "f(x) = x by P(x) implies f(x) = x"] {
        assert_eq!(check(&source.replace(line, ""))["status"], "open");
    }
}

#[test]
fn a_local_implication_needs_an_explicit_parent_occurrence() {
    let source = "predicate P() predicate A() predicate B()
    postulate spec rule { P() implies (A() implies B()) }
    postulate spec p { P() }
    postulate spec a { A() }
    spec t { B() } proof t {
        P() implies (A() implies B()) by rule()
        assume P()
        P() by p()
        A() by a()
        A() implies B() by P() implies (A() implies B())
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
    assert_eq!(row["sources"], json!([4, 5]));
    for line in [
        "P() by p()",
        "A() implies B() by P() implies (A() implies B())",
    ] {
        assert_eq!(check(&source.replace(line, ""))["status"], "open");
    }
}
