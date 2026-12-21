use super::*;
use serde_json::json;

mod reopen;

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

fn run(raw: Value, compact: bool) -> String {
    let json = raw.to_string();
    let source = render(&json, compact).unwrap();
    verify(&json, compact).unwrap();
    assert_eq!(source, render(&json, compact).unwrap());
    assert!(reopen(&source).is_ok(), "{source}");
    source
}

#[test]
fn empty_snapshot_is_copyable() {
    let source = run(json!([]), false);
    assert_eq!(source, "theorem {\n\n    show false\n}\n");
}

#[test]
fn ordered_keeps_operand_order_arity_nesting_and_double_negation() {
    let raw = json!([
        logic("or", vec![p(), logic("or", vec![q(), p()]), not(not(p()))]),
        logic("=", vec![constant("b"), constant("a")]),
        not(not(logic("=", vec![constant("a"), constant("b")]))),
    ]);
    let source = run(raw.clone(), false);
    assert!(source.contains("P(a) or (Q(a) or P(a)) or not not P(a)"));
    assert!(source.contains("b = a\n    not a != b"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(verify::snapshot(&expected, &source.replace("b = a", "a = b"), false).is_err());
    assert!(
        verify::snapshot(
            &expected,
            &source.replace("(Q(a) or P(a))", "Q(a) or P(a)"),
            false
        )
        .is_err()
    );
}

#[test]
fn compact_root_clause_keeps_antecedents_in_order() {
    let root = logic("or", vec![not(q()), p(), not(p())]);
    let nested = not(root.clone());
    let raw = json!([root, nested]);
    let text = run(raw.clone(), true);
    assert!(text.contains("P(a) if Q(a), P(a)"));
    assert!(text.contains("not (not Q(a) or P(a) or not P(a))"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(
        verify::snapshot(
            &expected,
            &text.replace("if Q(a), P(a)", "if P(a), Q(a)"),
            true
        )
        .is_err()
    );
    assert!(verify::snapshot(&expected, &text, false).is_err());
}

#[test]
fn compact_conjunctive_condition_keeps_nested_ast() {
    let raw = json!([logic("or", vec![p(), not(logic("and", vec![q(), q()]))])]);
    let text = run(raw.clone(), true);
    assert!(text.contains("P(a) if Q(a) and Q(a)"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(
        verify::snapshot(
            &expected,
            &text.replace("Q(a) and Q(a)", "Q(a), Q(a)"),
            true
        )
        .is_err()
    );
}

#[test]
fn groups_preserve_order_duplicates_and_adjacency() {
    let raw = json!([
        logic("or", vec![not(q()), p()]),
        logic("or", vec![p(), not(q())]),
        node("true", "Bool", vec![]),
        logic("or", vec![q(), p()]),
        logic("or", vec![not(p()), q()]),
    ]);
    let text = run(raw.clone(), true);
    assert!(text.contains("if Q(a) {\n        P(a)\n        P(a)\n    }"));
    assert!(text.contains("true\n    unless Q(a) {\n        P(a)\n        not P(a)\n    }"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(
        verify::snapshot(
            &expected,
            &text.replace(
                "        P(a)\n        not P(a)",
                "        not P(a)\n        P(a)"
            ),
            true
        )
        .is_err()
    );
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
    let source = run(raw.clone(), false);
    assert!(source.contains("rule h(x: A) @skid(#7) @weight(2) {"));
    assert!(source.contains("exists y: A @qid(#22) @skid(worker) @weight(3). x = y"));
    assert!(source.contains("trigger P(x), Q(x)\n        trigger ()\n        trigger Q(x)"));
    assert!(source.contains("no_pattern P(x)"));
    let expected = Snapshot::read(&raw.to_string()).unwrap();
    assert!(
        verify::snapshot(
            &expected,
            &source.replace("P(x), Q(x)", "Q(x), P(x)"),
            false
        )
        .is_err()
    );
}

#[test]
fn fresh_symbols_keep_the_observed_name_and_sort_in_stable_declaration_order() {
    let raw = json!([
        pred("Q", constant("x!1")),
        pred("P", constant("x!0")),
        pred("P", constant("x!1")),
    ]);
    let text = run(raw, false);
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
    let text = run(raw, false);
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
        assert!(render(&raw.to_string(), false).is_err(), "{raw}");
    }
}
