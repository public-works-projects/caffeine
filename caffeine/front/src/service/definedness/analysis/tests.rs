use super::*;
use caffeine_kernel::syntax::{Equation, Proof, ProofKind};

fn expr(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn int(n: i32) -> Expr {
    expr(&format!("$int.{n}"))
}

fn app(name: &str, args: Vec<Expr>) -> Expr {
    Expr::App(name.into(), args)
}

fn divide(a: Expr, b: Expr) -> Expr {
    app("$int.divTrunc", vec![a, b])
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::Eq(Box::new(a), Box::new(b))
}

fn implies(a: Expr, b: Expr) -> Expr {
    Expr::Imp(Box::new(a), Box::new(b))
}

fn not(a: Expr) -> Expr {
    implies(a, Expr::False)
}

fn or(a: Expr, b: Expr) -> Expr {
    Expr::Or(Box::new(a), Box::new(b))
}

fn and(a: Expr, b: Expr) -> Expr {
    not(or(not(a), not(b)))
}

fn exists(name: &str, body: Expr) -> Expr {
    not(all(name, not(body)))
}

fn all(name: &str, body: Expr) -> Expr {
    Expr::Forall(param(name), Box::new(body))
}

fn param(name: &str) -> Param {
    Param {
        name: name.into(),
        sort: "Int".into(),
    }
}

fn pos(line: usize) -> Pos {
    Pos { line, column: 1 }
}

fn spec(goal: Expr, premises: Vec<Expr>, names: &[&str]) -> Decl {
    Decl {
        sort_params: vec![],
        pos: pos(9),
        name: "claim".into(),
        kind: DeclKind::Theorem {
            params: names.iter().map(|name| param(name)).collect(),
            requires: premises.into_iter().map(|e| ("domain".into(), e)).collect(),
            goal,
            proof: Proof {
                pos: pos(10),
                kind: ProofKind::Todo,
            },
        },
    }
}

fn status(goal: Expr, names: &[&str]) -> &'static str {
    let results = analyze(&[spec(goal, vec![], names)]);
    assert_eq!(results.len(), 1);
    results[0].status
}

#[test]
fn a_local_nonzero_test_protects_both_conjunct_orders_and_the_spec_premise() {
    let domain = not(eq(expr("d"), int(0)));
    let comparison = eq(divide(int(2), expr("d")), int(1));
    assert_eq!(
        status(and(domain.clone(), comparison.clone()), &["d"]),
        "guarded"
    );
    assert_eq!(
        status(and(comparison.clone(), domain.clone()), &["d"]),
        "guarded"
    );
    let result = analyze(&[spec(comparison, vec![domain], &["d"])]);
    assert_eq!(result[0].status, "guarded");
}

#[test]
fn a_deciding_truth_differs_from_an_established_guard() {
    let q = divide(int(1), int(0));
    let partial = eq(q.clone(), q);
    assert_eq!(status(partial.clone(), &[]), "warning");
    assert_eq!(
        status(or(partial.clone(), not(partial.clone())), &[]),
        "warning"
    );
    assert_eq!(
        status(implies(partial.clone(), not(Expr::False)), &[]),
        "decisive"
    );
    assert_eq!(
        status(or(partial.clone(), not(Expr::False)), &[]),
        "decisive"
    );
    assert_eq!(status(or(not(Expr::False), partial), &[]), "decisive");
    let less = app("$scalar.lt", vec![expr("d"), int(0)]);
    assert_ne!(
        status(implies(less, eq(divide(int(1), expr("d")), int(1))), &["d"]),
        "warning"
    );
}

#[test]
fn a_partial_guard_cannot_be_used_to_justify_itself() {
    let divisor = divide(int(1), int(0));
    let guard = not(eq(divisor.clone(), int(0)));
    let q = eq(divide(int(5), divisor), int(1));
    assert_eq!(status(implies(guard, q), &[]), "warning");
    let if_term = app(
        "$ite",
        vec![eq(divide(int(1), int(0)), int(0)), int(1), int(1)],
    );
    assert_eq!(status(eq(if_term, int(1)), &[]), "warning");
}

#[test]
fn typed_numeric_constants_and_conditionals_supply_domain_facts() {
    let quotient = divide(int(5), int(-3));
    assert_eq!(status(eq(quotient, int(-1)), &[]), "guarded");
    let quotient = app("$real.div", vec![expr("$real.1/1"), expr("$real.-1/3")]);
    assert_eq!(status(eq(quotient, expr("$real.-3/1")), &[]), "guarded");
    let q = divide(int(1), expr("d"));
    let term = app("$ite", vec![eq(expr("d"), int(0)), int(0), q]);
    assert_eq!(status(eq(term, int(0)), &["d"]), "guarded");
}

#[test]
fn quantifiers_use_deciding_instances_and_never_assume_bound_name_identity() {
    let one = eq(divide(expr("d"), expr("d")), int(1));
    assert_eq!(status(exists("d", one), &[]), "decisive");
    let bad = and(eq(expr("d"), int(0)), eq(divide(int(1), expr("d")), int(0)));
    assert_eq!(status(exists("d", bad), &[]), "warning");
    let inner = all("d", eq(divide(int(1), expr("d")), int(0)));
    assert_eq!(
        status(implies(not(eq(expr("d"), int(0))), inner), &["d"]),
        "decisive"
    );
    let inner = all("d", eq(divide(int(1), expr("d")), int(1)));
    assert_eq!(
        status(implies(not(eq(expr("d"), int(0))), inner), &["d"]),
        "decisive"
    );
    let quotient = divide(int(1), expr("d"));
    let inner = all("d", eq(quotient.clone(), quotient));
    assert_eq!(
        status(implies(not(eq(expr("d"), int(0))), inner), &["d"]),
        "warning"
    );
}

fn definition(name: &str, body: Expr) -> Decl {
    Decl {
        sort_params: vec![],
        pos: pos(1),
        name: name.into(),
        kind: DeclKind::Def(
            vec![param("arg")],
            "Int".into(),
            vec![Equation {
                pos: pos(2),
                lhs: app(name, vec![expr("arg")]),
                rhs: body,
            }],
        ),
    }
}

#[test]
fn definition_calls_instantiate_requirements_and_keep_inner_origins() {
    let callee = definition("hidden", divide(int(1), expr("arg")));
    let theorem = spec(eq(app("hidden", vec![expr("n")]), int(1)), vec![], &["n"]);
    let findings = analyze(&[callee, theorem]);
    assert_eq!(findings.len(), 2);
    assert_eq!(
        (findings[0].name.as_str(), findings[0].pos),
        ("hidden", pos(2))
    );
    assert_eq!(findings[0].status, "warning");
    assert_eq!(findings[1].status, "warning");
    assert_eq!(findings[1].dependencies, vec![pos(2)]);
    let callee = definition("hidden", divide(int(1), expr("arg")));
    let domain = not(eq(expr("n"), int(0)));
    let theorem = spec(
        eq(app("hidden", vec![expr("n")]), int(1)),
        vec![domain],
        &["n"],
    );
    assert_eq!(analyze(&[callee, theorem])[1].status, "guarded");
}

#[test]
fn ignored_arguments_stay_strict_and_recursion_fails_closed() {
    let ignore = definition("ignore", int(1));
    let theorem = spec(
        eq(app("ignore", vec![divide(int(1), int(0))]), int(1)),
        vec![],
        &[],
    );
    assert_eq!(analyze(&[ignore, theorem])[0].status, "warning");

    let recursive = definition(
        "recursive",
        app("recursive", vec![divide(int(1), expr("arg"))]),
    );
    let theorem = spec(eq(app("recursive", vec![int(0)]), int(1)), vec![], &[]);
    assert_eq!(
        analyze(&[recursive.clone(), theorem])[1].status,
        "not-checked"
    );
    let theorem = spec(
        or(eq(app("recursive", vec![int(0)]), int(1)), not(Expr::False)),
        vec![],
        &[],
    );
    assert_eq!(analyze(&[recursive, theorem])[1].status, "decisive");
}

#[test]
fn exhaustion_is_local_and_reported() {
    let mut large = eq(divide(int(1), int(0)), int(1));
    for _ in 0..67 {
        large = not(large);
    }
    let large = spec(large, vec![], &[]);
    let small = spec(eq(divide(int(1), int(1)), int(1)), vec![], &[]);
    let results = analyze(&[large, small]);
    assert_eq!(results.len(), 2);
    assert_eq!(results[0].status, "not-checked");
    assert_eq!(results[1].status, "guarded");
}

#[test]
fn reasons_name_the_local_guard_the_deciding_branch_and_the_quantified_instance() {
    let domain = not(eq(expr("d"), int(0)));
    let q = eq(divide(int(1), expr("d")), int(0));
    let statement = spec(q.clone(), vec![domain], &["d"]);
    assert!(analyze(&[statement])[0].reason.contains("divisor `d`"));
    let statement = spec(implies(q, not(Expr::False)), vec![], &["d"]);
    assert!(
        analyze(&[statement])[0]
            .reason
            .contains("consequent is true")
    );
    let one = eq(divide(expr("d"), expr("d")), int(1));
    let statement = spec(exists("d", one), vec![], &[]);
    assert!(analyze(&[statement])[0].reason.contains("`d = 1`"));
}

#[test]
fn known_constructor_dispatch_checks_only_the_selected_body() {
    use caffeine_kernel::syntax::Constructor;

    let datatype = Decl {
        sort_params: vec![],
        pos: pos(1),
        name: "Choice".into(),
        kind: DeclKind::Data(vec![
            Constructor {
                name: "Safe".into(),
                fields: vec![],
            },
            Constructor {
                name: "Boxed".into(),
                fields: vec!["Int".into()],
            },
        ]),
    };
    let f = Decl {
        sort_params: vec![],
        pos: pos(2),
        name: "f".into(),
        kind: DeclKind::Def(
            vec![Param {
                name: "x".into(),
                sort: "Choice".into(),
            }],
            "Int".into(),
            vec![
                Equation {
                    pos: pos(3),
                    lhs: app("f", vec![expr("Safe")]),
                    rhs: int(1),
                },
                Equation {
                    pos: pos(4),
                    lhs: app("f", vec![app("Boxed", vec![expr("d")])]),
                    rhs: divide(int(1), expr("d")),
                },
            ],
        ),
    };
    let safe = spec(eq(app("f", vec![expr("Safe")]), int(1)), vec![], &[]);
    let bad = spec(
        eq(app("f", vec![app("Boxed", vec![int(0)])]), int(1)),
        vec![],
        &[],
    );
    let mut unknown = spec(eq(app("f", vec![expr("p")]), int(1)), vec![], &["p"]);
    let DeclKind::Theorem { params, .. } = &mut unknown.kind else {
        unreachable!()
    };
    params[0].sort = "Choice".into();
    let result = analyze(&[datatype, f, safe, bad, unknown]);
    assert_eq!(result.len(), 4);
    assert_eq!((result[0].pos, result[0].status), (pos(4), "warning"));
    assert_eq!(result[1].status, "guarded");
    assert_eq!(result[1].dependencies, vec![pos(3)]);
    assert_eq!(result[2].status, "warning");
    assert_eq!(result[2].dependencies, vec![pos(4)]);
    assert_eq!(result[3].status, "not-checked");
    assert_eq!(result[3].dependencies, vec![pos(3), pos(4)]);
}
