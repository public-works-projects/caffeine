use super::*;
use crate::syntax::{Constructor, Decl, DeclKind, Equation, Expr, Param};

const POS: Pos = Pos { line: 1, column: 1 };

fn declaration(name: &str, kind: DeclKind) -> Decl {
    Decl {
        pos: POS,
        name: name.into(),
        kind,
    }
}

fn add(env: &mut Env, name: &str, kind: DeclKind) {
    env.declare(&declaration(name, kind), |_| false).unwrap();
}

fn param(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn name(value: &str) -> Expr {
    Expr::Name(value.into())
}

fn app(symbol: &str, args: Vec<Expr>) -> Expr {
    Expr::App(symbol.into(), args)
}

fn eq(left: Expr, right: Expr) -> Expr {
    Expr::Eq(Box::new(left), Box::new(right))
}

fn all(symbol: &str, body: Expr) -> Expr {
    Expr::Forall(param(symbol, "A"), Box::new(body))
}

fn equation(lhs: Expr, rhs: Expr) -> Equation {
    Equation { pos: POS, lhs, rhs }
}

fn constructor(name: &str, fields: &[&str]) -> Constructor {
    Constructor {
        name: name.into(),
        fields: fields.iter().map(|field| (*field).into()).collect(),
    }
}

fn sorts() -> Env {
    let mut env = Env::default();
    add(&mut env, "A", DeclKind::Sort);
    add(&mut env, "B", DeclKind::Sort);
    env
}

fn tree() -> Env {
    let mut env = sorts();
    add(
        &mut env,
        "Tree",
        DeclKind::Data(vec![
            constructor("Leaf", &["A"]),
            constructor("Fork", &["Tree", "Tree"]),
        ]),
    );
    add(
        &mut env,
        "join",
        DeclKind::Function(vec!["A".into(), "A".into()], "A".into()),
    );
    env
}

#[test]
fn lowering_checks_arity_sorts_and_shadowing() {
    let mut env = sorts();
    add(
        &mut env,
        "p",
        DeclKind::Function(vec!["A".into()], BOOL.into()),
    );
    let locals = Locals::from([("x".into(), "B".into())]);
    assert!(
        env.lower(&app("p", vec![name("x")]), &locals, POS)
            .unwrap_err()
            .message
            .contains("expected sort `A`")
    );
    assert!(
        env.lower(&name("p"), &locals, POS)
            .unwrap_err()
            .message
            .contains("expects 1 arguments")
    );
    assert!(
        env.lower(&all("x", Expr::False), &locals, POS)
            .unwrap_err()
            .message
            .contains("shadows a local")
    );
}

#[test]
fn quantified_equality_ignores_binder_names_and_opening_is_capture_free() {
    let env = sorts();
    let locals = Locals::from([("y".into(), "A".into())]);
    let original = all("x", all("y", eq(name("x"), name("y"))));
    let renamed = all("a", all("b", eq(name("a"), name("b"))));
    let universal = env.lower(&original, &Locals::new(), POS).unwrap();
    assert_eq!(universal, env.lower(&renamed, &Locals::new(), POS).unwrap());
    let value = env.lower(&name("y"), &locals, POS).unwrap();
    let opened = universal.instantiate(&value);
    let expected = env
        .lower(&all("z", eq(name("y"), name("z"))), &locals, POS)
        .unwrap();
    assert_eq!(opened, expected);
    assert!(opened.contains_local("y"));
    assert_eq!(opened.to_string(), "(forall v0: A. (y = v0))");
}

#[test]
fn abstraction_and_simultaneous_substitution_preserve_free_locals() {
    let env = sorts();
    let locals = Locals::from([("x".into(), "A".into()), ("v0".into(), "A".into())]);
    let term = env.lower(&eq(name("x"), name("v0")), &locals, POS).unwrap();
    let x = env.lower(&name("x"), &locals, POS).unwrap();
    let v = env.lower(&name("v0"), &locals, POS).unwrap();
    let rewritten = term.subst(&BTreeMap::from([
        ("x".into(), v.clone()),
        ("v0".into(), x.clone()),
    ]));
    assert_eq!(rewritten, Term::eq(v, x));
    let quantified = Term::forall(&param("x", "A"), rewritten);
    assert_eq!(quantified.to_string(), "(forall v1: A. (v0 = v1))");
}

#[test]
fn quantified_clause_facts_preserve_parameter_order_under_existing_binders() {
    let mut env = sorts();
    let sees = declaration(
        "sees",
        DeclKind::Def(
            vec![param("x", "A")],
            BOOL.into(),
            vec![equation(
                app("sees", vec![name("x")]),
                all("q", eq(name("x"), name("q"))),
            )],
        ),
    );
    let facts = env.declare(&sees, |_| false).unwrap();
    assert_eq!(facts[0].0, "sees_forward");
    assert_eq!(
        facts[0].1.to_string(),
        "(forall v0: A. (forall v1: A. (sees(v0) implies (v0 = v1))))"
    );
    assert_eq!(facts[1].0, "sees_backward");
    assert_eq!(
        facts[1].1.to_string(),
        "(forall v0: A. ((forall v1: A. (v0 = v1)) implies sees(v0)))"
    );
}

fn evaluate_definition(base: Expr, recursive: Expr) -> Decl {
    declaration(
        "evaluate",
        DeclKind::Def(
            vec![param("tree", "Tree"), param("state", "A")],
            "A".into(),
            vec![
                equation(
                    app(
                        "evaluate",
                        vec![app("Leaf", vec![name("value")]), name("s")],
                    ),
                    base,
                ),
                equation(
                    app(
                        "evaluate",
                        vec![app("Fork", vec![name("left"), name("right")]), name("s")],
                    ),
                    recursive,
                ),
            ],
        ),
    )
}

#[test]
fn exhaustive_structural_definition_exposes_a_fact_for_each_clause() {
    let mut env = tree();
    let declaration = evaluate_definition(
        name("value"),
        app(
            "join",
            vec![
                app("evaluate", vec![name("left"), name("s")]),
                app("evaluate", vec![name("right"), name("s")]),
            ],
        ),
    );
    let facts = env.declare(&declaration, |_| false).unwrap();
    assert_eq!(
        facts
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["evaluate_Leaf", "evaluate_Fork"]
    );
    assert_eq!(
        facts[0].1.to_string(),
        "(forall v0: A. (forall v1: A. (evaluate(Leaf(v0), v1) = v0)))"
    );
    assert!(
        facts[1]
            .1
            .to_string()
            .contains("evaluate(Fork(v0, v1), v2) = join(evaluate(v0, v2), evaluate(v1, v2))")
    );
}

#[test]
fn definitions_reject_non_decreasing_calls() {
    let mut env = tree();
    let reconstruct = app("Fork", vec![name("left"), name("right")]);
    let same = evaluate_definition(name("value"), app("evaluate", vec![reconstruct, name("s")]));
    assert!(
        env.declare(&same, |_| false)
            .unwrap_err()
            .message
            .contains("immediate recursive child")
    );
    assert!(!env.known("evaluate"));
}

#[test]
fn descending_calls_can_vary_nonstructural_arguments() {
    let mut env = tree();
    let changes = evaluate_definition(
        name("s"),
        app(
            "evaluate",
            vec![name("left"), app("join", vec![name("s"), name("s")])],
        ),
    );
    let facts = env.declare(&changes, |_| false).unwrap();
    assert!(
        facts[1]
            .1
            .to_string()
            .contains("evaluate(v0, join(v2, v2))")
    );
}

#[test]
fn rejects_incomplete_definitions_and_empty_datatypes_without_mutations() {
    let mut env = tree();
    let decl = declaration("Void", DeclKind::Data(vec![constructor("Loop", &["Void"])]));
    assert!(
        env.declare(&decl, |_| false)
            .unwrap_err()
            .message
            .contains("no recursive fields")
    );
    assert!(!env.known("Void"));
    assert!(!env.known("Loop"));
    let mut definition = evaluate_definition(name("value"), name("s"));
    let DeclKind::Def(_, _, equations) = &mut definition.kind else {
        panic!()
    };
    equations.pop();
    assert!(
        env.declare(&definition, |_| false)
            .unwrap_err()
            .message
            .contains("missing a case for `Fork`")
    );
    assert!(!env.known("evaluate"));
}

mod ranks;
