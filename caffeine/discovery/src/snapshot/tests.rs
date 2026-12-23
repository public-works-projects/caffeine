use super::*;
use serde_json::json;

mod datatypes;
mod division;
#[path = "tests/mixed.rs"]
mod mixed_cases;
mod ordering;
#[path = "tests/real.rs"]
mod real_cases;
mod reopen;
mod shadowing;
#[path = "tests/word.rs"]
mod words;

fn node(name: &str, sort: &str, args: Vec<Value>) -> Value {
    let kind = match name {
        "true" => 256,
        "false" => 257,
        "=" => 258,
        "ite" => 260,
        "and" => 261,
        "or" => 262,
        "not" => 265,
        "<" => 516,
        "+" => 518,
        "*" => 521,
        "div" => 523,
        "mod" => 525,
        n if declarations::integer(n) => 512,
        _ => 49167,
    };
    json!(["app", name, kind, sort, args])
}

fn constant(name: &str) -> Value {
    node(name, "A", vec![])
}

fn pred(name: &str, arg: Value) -> Value {
    node(name, "Bool", vec![arg])
}

fn logic(name: &str, args: Vec<Value>) -> Value {
    node(name, "Bool", args)
}

fn p() -> Value {
    pred("P", constant("a"))
}

fn q() -> Value {
    pred("Q", constant("a"))
}

fn not(child: Value) -> Value {
    logic("not", vec![child])
}

fn run(raw: Value) -> String {
    let json = raw.to_string();
    let source = render(&json).unwrap();
    verify(&json).unwrap();
    assert_eq!(source, render(&json).unwrap());
    assert!(reopen(&source).is_ok(), "{source}");
    source
}

#[test]
fn empty_snapshot_is_copyable() {
    let source = run(json!([]));
    assert_eq!(source, "spec {\n\n    show false\n}\n");
}

#[test]
fn ordered_keeps_operand_order_arity_nesting_and_double_negation() {
    let raw = json!([
        logic("or", vec![p(), logic("or", vec![q(), p()]), not(not(p()))]),
        logic("=", vec![constant("b"), constant("a")]),
        not(not(logic("=", vec![constant("a"), constant("b")]))),
    ]);
    let source = run(raw.clone());
    assert!(source.contains("P(a) or (Q(a) or P(a)) or not not P(a)"));
    assert!(source.contains("b = a\n    not a != b"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(verify::snapshot(&expected, &source.replace("b = a", "a = b")).is_err());
    assert!(
        verify::snapshot(&expected, &source.replace("(Q(a) or P(a))", "Q(a) or P(a)")).is_err()
    );
}

#[test]
fn disjunctions_keep_separate_assertions_and_capture_order() {
    let raw = json!([
        logic("or", vec![not(q()), p()]),
        logic("or", vec![p(), not(q())]),
        logic("or", vec![p(), not(q())]),
        logic("or", vec![q(), p()]),
        logic("or", vec![p(), not(logic("and", vec![q(), q()]))]),
    ]);
    let text = run(raw.clone());
    assert!(text.contains("not Q(a) or P(a)\n    P(a) or not Q(a)\n    P(a) or not Q(a)\n"));
    assert!(text.contains("Q(a) or P(a)\n    P(a) or not (Q(a) and Q(a))"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(verify::snapshot(&expected, &text.replacen("    P(a) or not Q(a)\n", "", 1)).is_err());
}

#[test]
fn quantifier_names_scopes_and_trigger_groups_survive() {
    let x = json!(["var", 0, "A"]);
    let nested = json!([
        "exists", [["y", "A"]],
        logic("=", vec![json!(["var", 1, "A"]), x.clone()]),
        {"qid":{"int":22},"skid":"worker","weight":3,"patterns":[],"no_patterns":[]}
    ]);
    let raw = json!([[
        "forall", [["x", "A"]], nested,
        {"qid":"h","skid":{"int":7},"weight":2,
         "patterns":[[pred("P", x.clone()), pred("Q", x.clone())],[],[pred("Q", x.clone())]],
         "no_patterns":[pred("P", x)]}
    ]]);
    let source = run(raw.clone());
    assert!(source.contains("spec h(x: A) @skid(#7) @weight(2) {"));
    assert!(source.contains("exists y: A @qid(#22) @skid(worker) @weight(3). x = y"));
    assert!(source.contains("trigger P(x), Q(x)\n        trigger ()\n        trigger Q(x)"));
    assert!(source.contains("no_pattern P(x)"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(verify::snapshot(&expected, &source.replace("P(x), Q(x)", "Q(x), P(x)")).is_err());
}

#[test]
fn fresh_symbols_keep_the_observed_name_and_sort_in_stable_declaration_order() {
    let raw = json!([
        pred("Q", constant("x!1")),
        pred("P", constant("x!0")),
        pred("P", constant("x!1")),
    ]);
    let text = run(raw);
    assert!(text.find("constant x!0: A\n") < text.find("constant x!1: A\n"));
    assert_eq!(text.matches("constant x!1").count(), 1);
}

#[test]
fn arithmetic_and_ite_are_displayed_without_rewriting() {
    let num = |text| node(text, "Int", vec![]);
    let sum = node("+", "Int", vec![num("1"), num("2"), num("-3")]);
    let nested = node("+", "Int", vec![sum, num("4")]);
    let ite = node("ite", "Int", vec![p(), nested, num("0")]);
    let raw = json!([logic("<", vec![num("17"), ite])]);
    let text = run(raw.clone());
    let mut fork = raw;
    fork[0][4][1][1] = json!("if");
    assert_eq!(run(fork.clone()), text);
    fork[0][4][1][2] = json!(265);
    assert!(render(&fork.to_string()).is_err());
    assert!(text.contains("17 < (if P(a) then (1 + 2 + -3) + 4 else 0)"));
}

#[test]
fn malformed_trees_and_inconsistent_declarations_fail_closed() {
    let invalid = [
        json!([["var", 0, "Bool"]]),
        json!([logic("or", vec![p()])]),
        json!([p(), node("a", "Bool", vec![])]),
        json!([p(), pred("P", node("missing", "B", vec![]))]),
        json!([["app", "select", 769, "Bool", [p()]]]),
    ];
    for raw in invalid {
        assert!(render(&raw.to_string()).is_err(), "{raw}");
    }
}
