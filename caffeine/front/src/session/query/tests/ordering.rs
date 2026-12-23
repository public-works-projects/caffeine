use super::{assertions, close_cases, lower, lower_example, parser, snapshot};

#[test]
fn compare_under_a_binder_adds_exactly_one_checked_native_equation() {
    let query = lower_example(
        "spec target(a: Int) { forall b: Int. compare(a, b) = Less implies a < b }
proof target {
    allow compare
    allow compare_eq
    close
}",
        "target",
    );
    assert_eq!(
        query.origins,
        ["Checked definition · compare_eq", "Negated goal"]
    );
    assert!(
        query
            .script
            .contains("(declare-datatypes ((Ordering 0)) (((Less) (Equal) (Greater))))")
    );
    assert!(
        query
            .script
            .contains("(declare-fun compare (Int Int) Ordering)")
    );
    assert!(
        query
            .aliases
            .iter()
            .any(|a| a.ends_with("represents \"compare\""))
    );
    assert!(query.script.contains(":qid $caffeine.anonymous"));
    snapshot::reopen(&query.display).unwrap();
    let rows = assertions(&query.script);
    assert_eq!(rows.len(), 2);
    assert!(
        rows[0].contains("(= (compare v0 v1) (ite (< v0 v1) Less (ite (< v1 v0) Greater Equal)))")
    );
    assert!(rows[1].contains("(not (forall ((b Int))"));
    assert!(query.warnings.is_empty(), "{:?}", query.warnings);
}

#[test]
fn anonymous_copy_preserves_raw_identity_even_with_an_alias_lookalike() {
    let query = lower_example(
        "constant __z3_symbol_4c657373: Int
spec target(a: Int) { compare(a, __z3_symbol_4c657373) = Less }
proof target { close }",
        "target",
    );
    assert!(query.display.contains("data __z3_symbol_4f72646572696e67"));
    assert!(
        query
            .display
            .contains("function __z3_symbol_636f6d70617265")
    );
    let body = snapshot::reopen(&query.display).unwrap();
    let reopened = parser::parse(&query.display).unwrap();
    assert_eq!(reopened.snapshot.as_deref(), Some(query.display.as_str()));
    assert!(!reopened.has_ordering());
    assert!(
        body.contains("(declare-fun __z3_symbol_4c657373 () Int)"),
        "{body}"
    );
    let terminal = "(assert (not (= (compare a __z3_symbol_4c657373) Less)))";
    assert_eq!(assertions(&body).last(), Some(&terminal));
    assert_eq!(assertions(&query.script).last(), Some(&terminal));
    assert_eq!(body.matches(":qid compare_eq").count(), 1);
    let normalized = query.script.replace(
        ":pattern ((compare v0 v1)) :qid compare_eq",
        ":qid compare_eq :pattern ((compare v0 v1))",
    );
    assert_eq!(assertions(&body), assertions(&normalized));
    let replay = close_cases(&reopened.decls, &reopened.decls.last().unwrap().name)
        .unwrap()
        .remove(0)
        .goal;
    let same = lower(&reopened, &replay, 1500).unwrap();
    assert!(same.script.ends_with(&body));
}

#[test]
fn named_schematic_copy_regenerates_the_prelude_equation() {
    let query = lower_example(
        "function key[A](A) -> Int
spec target[A](x: A, a: Int) { compare(key[A](x), a) = Less }
proof target { close }",
        "target",
    );
    assert!(query.display.contains("spec query_goal()"));
    assert!(
        query.display.contains("compare(key[A](x), a) = Less"),
        "{}",
        query.display
    );
    assert!(!query.display.contains("data Ordering"));
    assert!(!query.display.contains("function compare"));
    assert!(!query.display.contains("compare_eq"));
    let again = lower_example(&query.display, "query_goal");
    assert_eq!(
        again.origins,
        ["Checked definition · compare_eq", "Negated goal"]
    );
    assert_eq!(again.script.matches(":qid compare_eq").count(), 1);
}

#[test]
fn constructor_use_alone_does_not_send_the_compare_equation() {
    let with_tags = lower_example(
        "spec target(x: Ordering) { x = Less }
proof target { close }",
        "target",
    );
    assert!(
        with_tags
            .script
            .contains("(declare-datatypes ((Ordering 0))")
    );
    assert!(!with_tags.script.contains("compare"));
    parser::parse(&with_tags.display).unwrap();
    let unrelated = lower_example("spec target { false }\nproof target { close }", "target");
    assert!(!unrelated.script.contains("Ordering"));
    assert!(!unrelated.script.contains("compare"));
}

#[test]
fn a_pattern_requires_the_rank_but_does_not_supply_a_formula_call() {
    let query = lower_example(
        "spec triggerOnly(n: Int) {
    n = n
    trigger compare(n, n)
}
postulate triggerOnly
spec target { false }
proof target {
    allow triggerOnly
    close
}",
        "target",
    );
    assert!(
        query
            .script
            .contains("(declare-fun compare (Int Int) Ordering)")
    );
    assert!(query.script.contains(":pattern ((compare n n))"));
    assert!(!query.script.contains("compare_eq"));
}
