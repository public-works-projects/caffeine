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
fn a_named_line_can_reuse_parent_rows_without_folding_the_child() {
    let implicit = LIFT.replace(&format!("    {APPLY}\n"), "");
    let doc = check(&implicit);
    assert_eq!(doc["checked"], true, "{doc}");
    let tree = &doc["scope"]["tree"];
    assert_eq!(tree["scopes"][1]["folded"], false);
    assert_eq!(tree["facts"][2]["scope"], 1);
    assert_eq!(tree["facts"][2]["support"], json!([1]));
    assert_eq!(tree["facts"][3]["scope"], 0);
    assert_eq!(tree["facts"][4]["scope"], 0);
    assert_eq!(tree["facts"][4]["sources"], json!([0, 3]));
    assert_eq!(tree["facts"][4]["support"], json!([]));

    let goal = implicit
        .replace("lifting { R()", "lifting { Q()")
        .replace("R() by finish()", "");
    // Q is stated only under P. The seed row lets `close` use it.
    for (cursor, met) in [(SEED, false), ("close", true)] {
        assert_eq!(at(&goal, cursor)["scope"]["tree"]["goals"][0]["met"], met);
    }
    let late = implicit
        .replace(SEED, "")
        .replace("close", "P() by seed()\n    close");
    // R is stated only under P, and the later P meets that at `close`.
    assert_eq!(check(&late)["status"], "checked");
    let early = implicit
        .replace(SEED, "")
        .replace("assume P()", "P() by seed()\n    assume P()");
    assert_eq!(check(&early)["checked"], true);

    let missing = include_str!("../../examples/steps/lifting.open.caf");
    assert_eq!(missing, implicit.replace("    P() by seed()\n", ""));
    assert_eq!(check(missing)["status"], "open");
}

#[test]
fn explicit_application_creates_a_separate_parent_occurrence() {
    let doc = check(LIFT);
    assert_eq!(doc["checked"], true, "{doc}");
    let facts = &doc["scope"]["tree"]["facts"];
    assert_eq!(facts[2]["formula"], "Q");
    assert_eq!(facts[2]["scope"], 1);
    assert_eq!(facts[4]["formula"], "Q");
    assert_eq!(facts[4]["scope"], 0);
    assert_eq!(facts[4]["sources"], json!([0, 3]));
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
fn one_written_line_can_use_a_chain_of_earlier_implications() {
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
    let flat = source.replace(APPLY, "");
    let doc = check(&flat);
    assert_eq!(doc["checked"], true, "{doc}");
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    let row = facts.last().unwrap();
    assert_eq!(row["reading"], "wide");
    assert_eq!(row["cited"], json!([0]));
    assert_eq!(row["sources"], json!([0, 1, 6]));
    assert_eq!(check(&flat.replace(SEED, ""))["status"], "open");
    let unwritten = check(&flat.replace("R() by Q() implies R()", ""));
    assert_eq!(unwritten["status"], "checked", "{unwritten}");
    let missing = flat
        .replace("P() implies Q() by pq()", "")
        .replace("assume P()", "");
    assert_eq!(check(&missing)["status"], "open");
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
    let seedless = check(&source.replace("P(x) by seed(x)", ""));
    assert_eq!(seedless["status"], "open", "{seedless}");
    // Without the root equation the last line holds under P(x) only.
    let skipped = check(&source.replace("f(x) = x by P(x) implies f(x) = x", ""));
    assert_eq!(skipped["checked"], true, "{skipped}");
    let row = skipped["scope"]["tree"]["facts"].as_array().unwrap().last();
    assert_eq!(row.unwrap()["scope"], 1);
}

#[test]
fn a_local_implication_gives_no_parent_row_by_itself() {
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
    assert_eq!(row["sources"], json!([5, 4]));
    assert_eq!(check(&source.replace("P() by p()", ""))["status"], "open");
    let line = "A() implies B() by P() implies (A() implies B())";
    let skipped = check(&source.replace(line, ""));
    assert_eq!(skipped["checked"], true, "{skipped}");
    let rows = skipped["scope"]["tree"]["facts"].as_array().unwrap();
    assert!(!rows.iter().any(|f| f["formula"] == "B" && f["scope"] == 0));
}
