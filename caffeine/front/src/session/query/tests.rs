mod datatypes;
mod ordering;
mod origins;
mod polymorphic;

use super::*;
use crate::parser;
use caffeine_kernel::close_cases;

fn lower_example(source: &str, theorem: &str) -> Query {
    let doc = parser::parse(source).unwrap();
    let goal = close_cases(&doc.decls, theorem).unwrap().remove(0).goal;
    lower(&doc, &goal, 1500).unwrap()
}

fn assertions(script: &str) -> Vec<&str> {
    script
        .lines()
        .filter(|line| line.starts_with("(assert "))
        .collect()
}

#[test]
fn display_tracks_renames_and_assertion_order() {
    let query = lower_example(
        "sort A
predicate P(A)
spec global(x: A) {
    P(x)
    trigger P(x)
}
postulate global
spec demo(x: A) {
    h: P(x)
    show P(x)
}
proof demo {
    allow global
    close
}",
        "demo",
    );
    assert_eq!(
        query.origins,
        [
            "allow global at line 13 · global",
            "Premise h",
            "Negated goal"
        ]
    );
    assert_eq!(
        query.aliases,
        ["allow global at line 13 · global · binder x → x_"]
    );
    assert!(
        query
            .display
            .contains("forall x_: A @qid(global) @trigger(P(x_))")
    );
    assert!(query.display.contains("    (not P(x))\n"));
    assert_eq!(query.origins.len(), assertions(&query.script).len());
    let reopened = snapshot::reopen(&query.display).unwrap();
    // The snapshot opener serializes qid before patterns.
    let script = query.script.replace(
        ":pattern ((P x_)) :qid global",
        ":qid global :pattern ((P x_))",
    );
    assert_eq!(assertions(&reopened), assertions(&script));
}

#[test]
fn spec_triggers_keep_their_declared_scope() {
    let query = lower_example(
        "sort A
predicate P(A)
predicate Q(A)
spec r(x: A) {
    forall y: A. P(x) implies Q(y)
    trigger P(x)
}
postulate r
spec demo() { false }
proof demo {
    allow r
    close
}",
        "demo",
    );
    assert!(query.script.contains("(forall ((x A)) (! (forall ((y A))"));
    assert_eq!(query.script.matches(":pattern ((P x))").count(), 1);
    assert_eq!(query.display.matches("@trigger(P(x))").count(), 1);
}

#[test]
fn reopened_snapshot_does_not_add_an_assertion_for_its_goal() {
    let source = "sort A
predicate P(A)
spec {
    (forall x: A @qid(q) @trigger(P(x)). P(x))
    show false
}
";
    let doc = parser::parse(source).unwrap();
    let name = &doc.decls.last().unwrap().name;
    let goal = close_cases(&doc.decls, name).unwrap().remove(0).goal;
    let query = lower(&doc, &goal, 1500).unwrap();
    assert_eq!(query.display, source);
    assert_eq!(query.origins, ["Copied assertion 1"]);
    assert_eq!(
        query.script,
        format!(
            "; caffeine-close\n; rlimit 1500\n{}",
            snapshot::reopen(source).unwrap()
        )
    );
}

#[test]
fn zero_arity_definition_use_is_disclosed() {
    let src = "function fact() -> Bool
spec fact_eq() { fact() = false }
defined fact by fact_eq
spec t() { fact }
proof t { close }";
    let doc = parser::parse(src).unwrap();
    let mut goal = close_cases(&doc.decls, "t").unwrap().remove(0).goal;
    goal.goal = Expr::Name("fact".into());
    let query = lower(&doc, &goal, 1500).unwrap();
    assert_eq!(
        query.warnings,
        ["Only explicit equations constrain definition calls in this query."]
    );
    assert!(query.display.contains("(not fact)"));
}

#[test]
fn negative_literals_reach_the_worker_as_numeric_atoms() {
    let query = lower_example(
        "spec negative(n: Int) { n < -1 }\nproof negative { close }",
        "negative",
    );
    assert_eq!(assertions(&query.script), ["(assert (not (< n -1)))"]);
    assert!(query.display.contains("(not (n < -1))"));
}

#[test]
fn explicit_numeric_metadata_discloses_the_solver_translation() {
    let source = "sort A
predicate P(A)
spec {
    forall x: A @qid(#17). P(x)
    show false
}";
    let doc = parser::parse(source).unwrap();
    let name = &doc.decls.last().unwrap().name;
    let q = lower_example(source, name);
    assert!(q.script.contains(":qid |#17|"), "{}", q.script);
    assert!(q.warnings.iter().any(|s| s.contains("Numeric quantifier")));
}

#[test]
fn named_instances_are_conditional_and_do_not_enable_triggers() {
    let src = "sort A
predicate P(A)
predicate Q(A)
spec step(x: A) {
    h: P(x)
    show Q(x)
}
postulate step
spec t(a: A) { Q(a) }
proof t {
    use step(a)
    close
}";
    let q = lower_example(src, "t");
    assert_eq!(
        assertions(&q.script),
        ["(assert (=> (P a) (Q a)))", "(assert (not (Q a)))"]
    );
    assert_eq!(q.origins, ["use step at line 11", "Negated goal"]);
    assert!(caffeine_kernel::check(&parser::parse(src).unwrap().decls, None).is_err());
    let more = src.replace(
        "spec t",
        "sort String\nconstant extra: A\nspec unrelated() { false }\npostulate unrelated\nspec t",
    );
    assert_eq!(q.script, lower_example(&more, "t").script);
}

#[test]
fn allowing_a_proof_never_imports_its_justification() {
    let src = "sort A
predicate P(A)
spec base(x: A) { P(x) }
postulate base
spec via(x: A) { P(x) }
proof via {
    use base(x)
    close
}
spec t(y: A) { P(y) }
proof t {
    allow via
    close
}";
    let q = lower_example(src, "t");
    assert!(q.script.contains(":qid via"));
    assert!(!q.script.contains("base"));
    assert!(caffeine_kernel::check(&parser::parse(src).unwrap().decls, None).is_err());
    let shadow = src.replace("spec t", "constant x_: A\nspec t");
    assert_eq!(q.script, lower_example(&shadow, "t").script);
}

#[test]
fn definitions_require_one_explicit_instance_per_computation() {
    let src = "sort A
function id(A) -> A
spec id_eq(x: A) { id(x) = x }
defined id by id_eq
spec t(a: A) { id(a) = a }
proof t {
    allow id
    close
}";
    let q = lower_example(src, "t");
    assert!(q.script.contains(":qid id_eq"));
    assert!(q.script.contains(":pattern ((id "));
    assert!(caffeine_kernel::check(&parser::parse(src).unwrap().decls, None).is_err());
    let used = src.replace("allow id", "use id(a)");
    assert!(caffeine_kernel::check(&parser::parse(&used).unwrap().decls, None).is_ok());
    let q = lower_example(&used, "t");
    assert_eq!(
        assertions(&q.script),
        ["(assert (= (id a) a))", "(assert (not (= (id a) a)))"]
    );
}

#[test]
fn generated_binders_ignore_unrelated_declarations() {
    let src = "sort A
function id(A) -> A
spec id_eq(x: A) { id(x) = x }
defined id by id_eq
spec t(a: A) { id(a) = a }
proof t {
    allow id
    close
}";
    let shadow = src.replace("spec t", "constant v0: A\nspec t");
    assert_eq!(
        lower_example(src, "t").script,
        lower_example(&shadow, "t").script
    );
}

#[test]
fn global_triggers_cannot_capture_a_local() {
    let src = "sort A
predicate R(A,A)
spec g(x: A) {
    R(x,x)
    trigger R(x,a)
}
postulate g
spec t(a: A) { R(a,a) }
proof t {
    allow g
    close
}";
    let doc = parser::parse(src).unwrap();
    let goal = close_cases(&doc.decls, "t").unwrap().remove(0).goal;
    assert!(
        lower(&doc, &goal, 1000)
            .err()
            .unwrap()
            .contains("Unknown trigger term 'a'")
    );
}

#[test]
fn defining_specs_keep_authored_patterns_for_both_kinds_of_offer() {
    let src = "sort A
function g(A) -> A
function f(A) -> A
spec f_eq(x: A) {
    f(x) = g(x)
    trigger g(x)
}
defined f by f_eq
spec demo(a: A) { f(a) = g(a) }
proof demo {
    allow f_eq
    close
}";
    for offer in ["allow f_eq", "allow f"] {
        let script = lower_example(&src.replace("allow f_eq", offer), "demo").script;
        assert!(script.contains(":pattern ((g x)) :qid f_eq"), "{script}");
    }
}
