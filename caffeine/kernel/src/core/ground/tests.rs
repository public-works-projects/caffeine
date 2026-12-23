use super::{Budget, LIMIT, Problem, refute};
use crate::core::{BOOL, Env, Locals, Term};
use crate::syntax::{Constructor, Decl, DeclKind, Expr, Param, Pos};

mod extended;
mod parameterized;

const POS: Pos = Pos { line: 1, column: 1 };

fn declare(env: &mut Env, name: &str, kind: DeclKind) {
    env.declare(
        &Decl {
            sort_params: Vec::new(),
            name: name.into(),
            kind,
            pos: POS,
        },
        |_| false,
    )
    .unwrap();
}

fn signature(env: &mut Env, name: &str, inputs: &[&str], output: &str) {
    let inputs = inputs.iter().map(|sort| (*sort).into()).collect();
    declare(env, name, DeclKind::Function(inputs, output.into()));
}

fn constructor(name: &str, fields: &[&str]) -> Constructor {
    Constructor {
        name: name.into(),
        fields: fields.iter().map(|s| (*s).into()).collect(),
    }
}

fn lower(env: &Env, expr: &Expr) -> Term {
    env.lower(expr, &Locals::new(), POS).unwrap()
}

fn constant(env: &Env, name: &str) -> Term {
    lower(env, &Expr::Name(name.into()))
}

fn app(name: &str, args: Vec<Expr>) -> Expr {
    Expr::App(name.into(), args)
}

fn name(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn falsity(env: &Env) -> Term {
    lower(env, &Expr::False)
}

fn functions() -> Env {
    let mut env = Env::default();
    declare(&mut env, "A", DeclKind::Sort);
    signature(&mut env, "a", &[], "A");
    signature(&mut env, "b", &[], "A");
    signature(&mut env, "f", &["A"], "A");
    signature(&mut env, "P", &["A"], BOOL);
    env
}

fn naturals() -> Env {
    let mut env = Env::default();
    declare(
        &mut env,
        "N",
        DeclKind::Data(vec![constructor("zero", &[]), constructor("succ", &["N"])]),
    );
    signature(&mut env, "x", &[], "N");
    signature(&mut env, "y", &[], "N");
    env
}

#[test]
fn twice_needs_both_explicit_instances_and_the_seed() {
    let env = functions();
    let a = name("a");
    let fa = app("f", vec![a.clone()]);
    let ffa = app("f", vec![fa.clone()]);
    let predicate = |t| lower(&env, &app("P", vec![t]));
    let first = predicate(a);
    let middle = predicate(fa);
    let goal = predicate(ffa);
    let step1 = Term::imp(first.clone(), middle.clone());
    let step2 = Term::imp(middle, goal.clone());
    let facts = [first, step1, step2];
    assert_eq!(refute(&env, &facts, &goal), Ok(()));
    for omitted in 0..facts.len() {
        let facts: Vec<_> = facts
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != omitted)
            .map(|(_, t)| t.clone())
            .collect();
        let open = refute(&env, &facts, &goal).unwrap_err();
        let message = open.message();
        assert!(message.contains("The ground facts still allow the goal to be false."));
        assert!(message.contains("P(f(f(a))) is false"));
        assert_eq!(refute(&env, &facts, &goal), Err(open));
    }
}

#[test]
fn congruence_propagates_through_functions_into_predicate_values() {
    let env = functions();
    let eq = Term::eq(constant(&env, "a"), constant(&env, "b"));
    let source = |s| lower(&env, &app("P", vec![app("f", vec![name(s)])]));
    assert_eq!(
        refute(&env, &[eq.clone(), source("a")], &source("b")),
        Ok(())
    );
    assert!(refute(&env, &[source("a")], &source("b")).is_err());
    assert!(refute(&env, &[eq], &falsity(&env)).is_err());
}

#[test]
fn booleans_are_two_values_including_inside_function_arguments() {
    let mut env = functions();
    signature(&mut env, "g", &[BOOL], "A");
    signature(&mut env, "p", &[], BOOL);
    let p = constant(&env, "p");
    let application = |arg| lower(&env, &app("g", vec![arg]));
    let true_expr = Expr::Imp(Box::new(Expr::False), Box::new(Expr::False));
    let true_branch = Term::eq(application(name("p")), application(true_expr));
    let false_branch = Term::eq(application(name("p")), application(Expr::False));
    assert_eq!(refute(&env, std::slice::from_ref(&p), &true_branch), Ok(()));
    assert!(refute(&env, &[p], &false_branch).is_err());
    let goal = Term::eq(constant(&env, "a"), constant(&env, "a"));
    assert_eq!(refute(&env, &[], &goal), Ok(()));
}

#[test]
fn handles_boolean_splitting_and_negated_implication() {
    let env = functions();
    let a = app("P", vec![name("a")]);
    let b = app("P", vec![name("b")]);
    let a_or_b = lower(&env, &Expr::Or(Box::new(a.clone()), Box::new(b.clone())));
    let a = lower(&env, &a);
    let b = lower(&env, &b);
    assert_eq!(
        refute(&env, &[a_or_b.clone(), Term::imp(a.clone(), b.clone())], &b),
        Ok(())
    );
    assert!(refute(&env, &[a_or_b], &b).is_err());
    let false_term = falsity(&env);
    let negation = Term::imp(a.clone(), false_term.clone());
    assert_eq!(refute(&env, &[Term::imp(negation, false_term)], &a), Ok(()));
}

#[test]
fn constructors_are_disjoint_and_injective_but_other_functions_need_not_be() {
    let mut env = naturals();
    signature(&mut env, "f", &["N"], "N");
    let x = constant(&env, "x");
    let y = constant(&env, "y");
    let equal = Term::eq(x, y);
    let equal_apps = |head| {
        Term::eq(
            lower(&env, &app(head, vec![name("x")])),
            lower(&env, &app(head, vec![name("y")])),
        )
    };
    assert_eq!(refute(&env, &[equal_apps("succ")], &equal), Ok(()));
    assert!(
        refute(&env, &[equal_apps("f")], &equal)
            .unwrap_err()
            .message()
            .contains("partial datatype")
    );
    let succ_x = lower(&env, &app("succ", vec![name("x")]));
    let clash = Term::eq(succ_x, constant(&env, "zero"));
    assert_eq!(refute(&env, &[clash], &falsity(&env)), Ok(()));
}

#[test]
fn constructor_cycle_via_two_equalities_closes_but_one_edge_does_not() {
    let env = naturals();
    let succ = |s| lower(&env, &app("succ", vec![name(s)]));
    let one = Term::eq(constant(&env, "x"), succ("y"));
    let two = Term::eq(constant(&env, "y"), succ("x"));
    assert_eq!(refute(&env, &[one.clone(), two], &falsity(&env)), Ok(()));
    assert!(
        refute(&env, &[one], &falsity(&env))
            .unwrap_err()
            .message()
            .contains("With partial datatype reasoning, a Boolean assignment survives")
    );
}

#[test]
fn nullary_enumeration_is_exhaustive_without_forcing_a_specific_value() {
    let mut env = Env::default();
    declare(
        &mut env,
        "Color",
        DeclKind::Data(vec![constructor("red", &[]), constructor("blue", &[])]),
    );
    signature(&mut env, "x", &[], "Color");
    let equal = |s| Expr::Eq(Box::new(name("x")), Box::new(name(s)));
    let covers = lower(
        &env,
        &Expr::Or(Box::new(equal("red")), Box::new(equal("blue"))),
    );
    assert_eq!(refute(&env, &[], &covers), Ok(()));
    assert!(refute(&env, &[], &lower(&env, &equal("red"))).is_err());
}

#[test]
fn unsupported_nonbooleans_and_nested_quantifiers_fail_even_after_false() {
    let mut env = functions();
    signature(&mut env, "wrap", &[BOOL], BOOL);
    let quantified = Expr::Forall(
        Param {
            name: "x".into(),
            sort: "A".into(),
        },
        Box::new(Expr::False),
    );
    let nested = lower(&env, &app("wrap", vec![quantified]));
    let false_term = falsity(&env);
    let nonboolean = constant(&env, "a");
    assert!(
        refute(&env, &[false_term.clone(), nested], &false_term)
            .unwrap_err()
            .message()
            .contains("quantified")
    );
    assert!(
        refute(&env, &[], &nonboolean)
            .unwrap_err()
            .message()
            .contains("Boolean")
    );
}

#[test]
fn budget_exhaustion_is_an_error_even_for_a_closed_problem() {
    let mut problem = Problem::new();
    problem.clauses.push(vec![]);
    assert_eq!(problem.search(&mut Budget(0)), Err(LIMIT));
    assert_eq!(problem.search(&mut Budget(100)), Ok(None));
}
