#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const DEAD: &str = include_str!("../../examples/steps/dead.caf");
const CLASH: &str = "false by lnc(X(a))";
const B: &str = "B(a) by A(a) or B(a)";
const C: &str = "C(a) by right(a)";
const DECL: &str = "predicate P() predicate Q() predicate R() predicate S()";

fn at(source: &str, needle: &str) -> Value {
    serde_json::from_str(&check_source(source, source.rfind(needle).unwrap())).unwrap()
}

fn check(source: &str) -> Value {
    at(source, "close")
}

#[test]
fn a_refutation_can_select_the_other_alternative_without_adding_a_parent_row() {
    let doc = check(DEAD);
    assert_eq!(doc["checked"], true, "{doc}");
    let tree = &doc["scope"]["tree"];
    let facts = tree["facts"].as_array().unwrap();
    assert!(
        !facts
            .iter()
            .any(|f| f["formula"] == "not A(a)" || f["formula"] == "A(a) implies false")
    );
    let row = |text: &str| facts.iter().find(|f| f["formula"] == text).unwrap();
    assert_eq!(row("false")["scope"], 1);
    let b = row("B(a)");
    assert_eq!(b["scope"], 0);
    assert_eq!(b["support"], json!([]));
    assert_eq!(b["needed"][0], "not A(a)");
    let ids = b["sources"].as_array().unwrap();
    for text in ["A(a) or B(a)", "A(a)", "false"] {
        assert!(ids.contains(&row(text)["id"]), "{b}");
    }
    assert_eq!(row("C(a)")["scope"], 0);
    let named = DEAD.replace(B, &format!("not A(a) by A(a) implies false\n    {B}"));
    assert_eq!(check(&named)["checked"], true);
}

#[test]
fn the_root_still_needs_the_explicit_surviving_alternative() {
    for instead in ["", "not A(a) implies B(a) by A(a) or B(a)"] {
        let doc = check(&DEAD.replace(B, instead));
        assert_eq!(doc["status"], "open", "{doc}");
        assert_eq!(doc["error"]["message"], "right(a) needs B(a)");
    }
    let src = DEAD.replace(B, "").replace(C, "C(a) by false");
    assert_eq!(check(&src)["checked"], false);
    let no_explosion = DEAD.replace(B, "").replace(C, "");
    assert_eq!(check(&no_explosion)["status"], "open");
}

#[test]
fn a_future_or_missing_clash_is_not_a_refutation_at_this_prefix() {
    let early = DEAD
        .replace(CLASH, "")
        .replace(B, &format!("{B}\n    {CLASH}"));
    for src in [DEAD.replace(CLASH, ""), early] {
        let doc = check(&src);
        assert_eq!(doc["status"], "open", "{doc}");
        assert_eq!(
            doc["error"]["message"],
            "A(a) or B(a) needs not A(a). Cover still needs B(a) under A(a)"
        );
    }
    let goal = DEAD
        .replace("out(a: T) { C(a)", "out(a: T) { not A(a)")
        .replace(B, "")
        .replace(C, "");
    assert_eq!(at(&goal, CLASH)["scope"]["tree"]["goals"][0]["met"], false);
    assert_eq!(check(&goal)["scope"]["tree"]["goals"][0]["met"], true);
}

#[test]
fn an_actual_child_can_witness_identity_but_a_goal_alone_cannot() {
    let src = format!(
        "{DECL}
        spec t {{ (P() implies (P() or R())) and ((P() implies P()) or R()) }}
        proof t {{ assume P()
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["tree"]["facts"].as_array().unwrap().len(), 1);
    assert_eq!(check(&src.replace("assume P()", ""))["status"], "open");
}

#[test]
fn nested_discharge_preserves_the_outer_hypothesis() {
    let src = format!(
        "{DECL}
        postulate spec yes {{ P() implies (Q() implies R()) }}
        postulate spec no {{ P() implies (Q() implies not R()) }}
        postulate spec use_not_q {{ not Q() implies S() }}
        spec t {{ P() implies S() }} proof t {{
        P() implies (Q() implies R()) by yes()
        P() implies (Q() implies not R()) by no()
        assume P()
        assume Q()
        false by lnc(R())
        S() by use_not_q()
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    let last = facts.last().unwrap();
    assert_eq!(last["scope"], 1);
    assert_eq!(last["support"], json!([2]));
    let root = src.replace("spec t { P() implies S()", "spec t { S()");
    assert_eq!(check(&root)["status"], "open");
    let both = root
        .replace("spec t { S()", "spec t { not (P() and Q())")
        .replace("S() by use_not_q()", "");
    assert_eq!(check(&both)["checked"], true);
    let reversed = both.replace("not (P() and Q())", "not (Q() and P())");
    assert_eq!(check(&reversed)["checked"], true);
}

#[test]
fn a_false_in_an_unrelated_scope_does_not_refute_another_opening() {
    let src = format!(
        "{DECL}
        postulate spec pos {{ P() implies R() }}
        postulate spec neg {{ P() implies not R() }}
        postulate spec other {{ Q() implies S() }}
        spec t {{ not Q() }} proof t {{
        P() implies R() by pos()
        P() implies not R() by neg()
        Q() implies S() by other()
        assume P()
        assume Q()
        false by lnc(R())
        close }}"
    );
    assert_eq!(check(&src)["status"], "open");
    let root = src
        .replace("spec t", "postulate spec bad { false } spec t")
        .replace("false by lnc(R())", "false by bad()");
    assert_eq!(check(&root)["status"], "open");
}

#[test]
fn refuting_a_condition_does_not_lift_the_opposite_branch() {
    let src = DEAD.replace(
        B,
        "not A(a) implies B(a) by A(a) or B(a)\n    assume not A(a)",
    );
    let doc = check(&src);
    assert_eq!(doc["status"], "open", "{doc}");
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    let result = facts.last().unwrap();
    assert_eq!(result["formula"], "C(a)");
    assert_eq!(result["scope"], 2);
    let applied = src.replace(C, &format!("B(a) by not A(a) implies B(a)\n    {C}"));
    assert_eq!(check(&applied)["checked"], true);
    assert_eq!(check(&applied.replace(CLASH, ""))["status"], "open");
    assert_eq!(
        check(&applied.replace("assume not A(a)", ""))["checked"],
        true
    );
}
