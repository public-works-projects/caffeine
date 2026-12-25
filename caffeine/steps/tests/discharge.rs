#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const DEAD: &str = include_str!("../../examples/steps/dead.caf");
const CLASH: &str = "false by lnc(X(a))";
const B: &str = "B(a) by A(a) or B(a)";
const C: &str = "C(a) by right(a)";
const DECL: &str = "predicate P() predicate Q() predicate R() predicate S()";

// The clash requires an authored equality substitution inside A. The root
// rows alone cannot derive B by propositional propagation.
const CHILD_CLASH: &str = "sort T predicate A(T) predicate B(T) predicate C(T) predicate X(T)
postulate spec either(x: T) { A(x) or B(x) }
postulate spec ax(x: T) { X(x) }
postulate spec anx(x: T, y: T) { A(x) implies not X(y) }
postulate spec eq(x: T, y: T) { A(x) implies x = y }
postulate spec right(x: T) { B(x) implies C(x) }
spec out(a: T, b: T) { C(a) }
proof out {
    A(a) or B(a) by either(a)
    X(b) by ax(b)
    A(a) implies not X(a) by anx(a, a)
    A(a) implies a = b by eq(a, b)
    assume A(a)
    X(a) by X(b)
    false by lnc(X(a))
    B(a) by A(a) or B(a)
    C(a) by right(a)
    close
}";

fn at(source: &str, needle: &str) -> Value {
    serde_json::from_str(&check_source(source, source.rfind(needle).unwrap())).unwrap()
}

fn check(source: &str) -> Value {
    at(source, "close")
}

#[test]
fn an_actual_child_refutation_can_select_the_other_alternative() {
    let doc = check(CHILD_CLASH);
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
    assert_eq!(b["reading"], "wide");
    assert_eq!(b["cited"], json!([row("A(a) or B(a)")["id"]]));
    assert_eq!(
        b["partners"],
        json!([[row("false")["id"], row("A(a)")["id"]]])
    );
    assert_eq!(row("C(a)")["scope"], 0);
    let named = CHILD_CLASH.replace(B, &format!("not A(a) by A(a) implies false\n    {B}"));
    let reply = check(&named);
    assert_eq!(reply["checked"], true, "{reply}");
    let named = reply["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["formula"] == "not A(a)")
        .unwrap();
    assert_eq!(named["scope"], 0);
    assert_eq!(
        named["cited"],
        json!([row("false")["id"], row("A(a)")["id"]])
    );
}

#[test]
fn a_named_application_can_prove_its_premise_from_earlier_root_rows() {
    for instead in ["", "not A(a) implies B(a) by A(a) or B(a)"] {
        let doc = check(&DEAD.replace(B, instead));
        assert_eq!(doc["checked"], true, "{doc}");
        let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
        assert!(
            !facts
                .iter()
                .any(|f| f["formula"] == "B(a)" && f["scope"] == 0)
        );
        let result = facts.last().unwrap();
        assert_eq!(result["scope"], 0);
        assert_eq!(result["reading"], "application");
        assert_eq!(
            result["witnesses"],
            json!(["A(a) or B(a)", "A(a) implies false"])
        );
        assert_eq!(result["sources"], json!([0, 6, 3]));
        assert_eq!(result["conditional_inputs"][0]["body"], 6);
        assert_eq!(result["discharged"], json!([3]));
    }
    let src = DEAD.replace(B, "").replace(C, "C(a) by false");
    assert_eq!(check(&src)["checked"], false);
    let no_explosion = DEAD.replace(B, "").replace(C, "");
    assert_eq!(check(&no_explosion)["status"], "open");
}

#[test]
fn a_future_or_missing_clash_is_not_a_refutation_at_this_prefix() {
    let early = CHILD_CLASH
        .replace(CLASH, "")
        .replace(B, &format!("{B}\n    {CLASH}"));
    for src in [CHILD_CLASH.replace(CLASH, ""), early] {
        let doc = check(&src);
        assert_eq!(doc["status"], "checked", "{doc}");
        let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
        let result = facts
            .iter()
            .find(|f| f["formula"] == "B(a)" && f["scope"] == 0)
            .unwrap();
        assert_eq!(
            result["conditional_inputs"][0]["formula"],
            "A(a) implies X(a)"
        );
        assert_eq!(result["sources"], json!([0, 2, 7, 4]));
        // The equation carries X(b) to X(a) without its own line.
        let unspelled = src.replace("X(a) by X(b)", "");
        assert_eq!(check(&unspelled)["status"], "checked");
        let missing = unspelled.replace("X(b) by ax(b)", "");
        assert_eq!(check(&missing)["status"], "open");
    }
    let goal = CHILD_CLASH
        .replace("out(a: T, b: T) { C(a)", "out(a: T, b: T) { not A(a)")
        .replace(B, "")
        .replace(C, "");
    // The rows above the clash already force the goal.
    for cursor in [CLASH, "close"] {
        assert_eq!(at(&goal, cursor)["scope"]["tree"]["goals"][0]["met"], true);
    }
}

#[test]
fn an_identity_goal_closes_with_or_without_a_child() {
    let src = format!(
        "{DECL}
        spec t {{ (P() implies (P() or R())) and ((P() implies P()) or R()) }}
        proof t {{ assume P()
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["tree"]["facts"].as_array().unwrap().len(), 1);
    assert_eq!(check(&src.replace("assume P()", ""))["status"], "checked");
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
    // The rule alone gives `false` at the root, which refutes anything.
    assert_eq!(check(&root)["status"], "checked");
}

#[test]
fn refuting_a_condition_does_not_lift_the_opposite_branch() {
    let src = CHILD_CLASH.replace(
        B,
        "not A(a) implies B(a) by A(a) or B(a)\n    assume not A(a)",
    );
    let doc = check(&src);
    assert_eq!(doc["status"], "checked", "{doc}");
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    let result = facts.last().unwrap();
    assert_eq!(result["formula"], "C(a)");
    assert_eq!(result["scope"], 0);
    assert_eq!(
        result["conditional_inputs"][0]["formula"],
        "A(a) implies false"
    );
    assert!(
        !facts
            .iter()
            .any(|r| r["formula"] == "B(a)" && r["scope"] == 0)
    );
    let applied = src.replace(C, &format!("B(a) by not A(a) implies B(a)\n    {C}"));
    assert_eq!(check(&applied)["checked"], true);
    let no_clash = applied.replace(CLASH, "");
    assert_eq!(check(&no_clash)["status"], "checked");
    let unspelled = no_clash.replace("X(a) by X(b)", "");
    assert_eq!(check(&unspelled)["status"], "checked");
    assert_eq!(
        check(&unspelled.replace("X(b) by ax(b)", ""))["status"],
        "open"
    );
    assert_eq!(
        check(&applied.replace("assume not A(a)", ""))["checked"],
        true
    );
}
