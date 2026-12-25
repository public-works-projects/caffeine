#![forbid(unsafe_code)]

use caffeine_steps::{check_source, tokens_json};
use serde_json::{Value, json};

const FILE: &str = include_str!("../../examples/steps/replace.caf");
const PAIR: &str = "R(x, x) by pair(x, y)";
const EQUATION: &str = "x = y by equal(x, y)";
const BOTH: &str = "R(y, y) by x = y";
const FIRST: &str = "R(y, x) by x = y";

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.find("close").unwrap())).unwrap()
}

fn span(src: &str, text: &str, kind: &str) -> Value {
    let start = src.find(text).unwrap();
    json!({"kind":kind,"start":start,"end":start+text.len()})
}

#[test]
fn partial_and_total_replacement_keep_the_first_actual_inputs() {
    let src = format!("// λ\n{FILE}").replace(EQUATION, &format!("{EQUATION}\n    {EQUATION}"));
    let doc = check(&src);
    assert_eq!(doc["status"], "checked", "{doc}");
    assert_eq!(doc["specs"][0]["postulates"], json!(["equal", "pair"]));
    let facts = &doc["scope"]["facts"];
    for (i, formula) in [(4, "R(y, y)"), (5, "R(y, x)")] {
        let fact = &facts[i];
        assert_eq!(fact["formula"], formula);
        assert_eq!(fact["reason_kind"], "wide");
        assert_eq!(fact["reason"], "x = y");
        assert_eq!(
            fact["inputs"],
            json!([
                span(&src, EQUATION, "premise"),
                span(&src, PAIR, "premise")
            ])
        );
    }
    let at = src.find(FIRST).unwrap();
    let incoming: Value = serde_json::from_str(&check_source(&src, at)).unwrap();
    assert_eq!(incoming["scope"]["facts"].as_array().unwrap().len(), 5);
    let tokens: Value = serde_json::from_str(&tokens_json(&src)).unwrap();
    assert_eq!(tokens["resolved"], true);
    assert_eq!(check(&FILE.replace(BOTH, ""))["checked"], true);
}

#[test]
fn missing_facts_and_unrelated_changes_leave_the_step_open() {
    for (src, msg) in [
        (FILE.replace(PAIR, ""), "The available facts do not establish R(y, y)"),
        (
            FILE.replace(PAIR, "").replace(BOTH, ""),
            "The available facts do not establish R(y, x)",
        ),
        (FILE.replace(EQUATION, ""), "Still need x = y"),
        (
            FILE.replace("spec replace(x: A,", "spec replace(z: A, x: A,")
                .replace(BOTH, "R(y, z) by x = y"),
            "The available facts do not establish R(y, z)",
        ),
        (
            FILE.replace(BOTH, "R(x, x) by x = y"),
            "R(x, x) is already in scope. x = y plays no part in reaching it.",
        ),
        (
            include_str!("../../examples/steps/twice.caf").replace("by step(a)", "by a = f(a)"),
            "Still need a = f(a)",
        ),
    ] {
        let doc = check(&src);
        assert_eq!(doc["status"], "open", "{doc}");
        assert!(
            doc["error"]["message"].as_str().unwrap().starts_with(msg),
            "{doc}"
        );
        assert_eq!(doc["specs"], json!([]));
    }
    // The sides of an equation have no order.
    let turned = FILE.replace("by x = y", "by y = x");
    assert_eq!(check(&turned)["checked"], true);
}

fn trial(eq: &str, before: &str, after: &str) -> String {
    format!(
        "sort A
function f(A) -> A
predicate P(A)
predicate R(A, A)
postulate spec prior(x: A, y: A) {{ {eq} implies {before} }}
spec test(x: A, y: A) {{ {eq} implies {after} }}
proof test {{
    assume {eq}
    {before} by prior(x, y)
    {after} by {eq}
    close
}}"
    )
}

#[test]
fn earlier_equations_nested_terms_and_both_directions() {
    for (eq, before, after) in [
        ("x = y", "P(x)", "P(y)"),
        ("x = y", "P(f(y))", "P(f(x))"),
        ("x = y", "R(x, y)", "R(y, x)"),
        ("f(x) = y", "R(f(f(x)), y)", "R(f(y), f(x))"),
        ("x = y", "f(x) = x", "f(y) = x"),
    ] {
        let doc = check(&trial(eq, before, after));
        assert_eq!(doc["status"], "checked", "{doc}");
        assert_eq!(doc["specs"][0]["postulates"], json!(["prior"]));
    }
}

#[test]
fn one_equation_may_be_used_repeatedly_but_not_change_the_predicate() {
    for (before, after, status) in [
        ("P(x)", "P(f(f(x)))", "checked"),
        ("R(x, x)", "P(f(x))", "open"),
        ("P(f(f(x)))", "P(x)", "checked"),
    ] {
        assert_eq!(check(&trial("x = f(x)", before, after))["status"], status);
    }
    let src =
        trial("x = y", "P(x)", "Q(y)").replace("predicate P(A)", "predicate P(A)\npredicate Q(A)");
    assert_eq!(check(&src)["status"], "open");
}

#[test]
fn an_equation_gives_its_consequences_but_not_an_identity() {
    for (goal, status) in [
        ("x = x", "open"),
        ("y = x", "checked"),
        ("f(x) = f(y)", "checked"),
    ] {
        let duplicate = trial("x = y", "x = y", goal);
        let alone = duplicate.replace("x = y by prior(x, y)", "");
        for src in [duplicate, alone] {
            assert_eq!(check(&src)["status"], status, "{src}");
        }
    }
}

#[test]
fn both_sides_must_be_terms_of_one_sort_even_in_a_citation() {
    for bad in ["x = k()", "k() = x", "R(x, y) = y", "x = R(x, y)", "x = z"] {
        let src = FILE.replace("sort A", "sort A\nsort B\nfunction k() -> B");
        for edit in [
            src.replace("x = y", bad),
            src.replace("by x = y", &format!("by {bad}")),
        ] {
            assert_eq!(check(&edit)["status"], "invalid", "{edit}");
        }
    }
}
