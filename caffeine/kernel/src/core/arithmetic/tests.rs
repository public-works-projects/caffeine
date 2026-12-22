use super::{Checker, Failure, Rule};
use crate::core::{BOOL, Kind, Term};
use crate::syntax::Param;

mod lookup;

fn int(literal: &str) -> Term {
    Term::new("Int", Kind::App(format!("$int.{literal}"), vec![]))
}

fn local(name: &str, sort: &str) -> Term {
    Term::new(sort, Kind::Local(name.into()))
}

fn arith(op: &str, left: Term, right: Term) -> Term {
    Term::new("Int", Kind::App(format!("$int.{op}"), vec![left, right]))
}

fn add(left: Term, right: Term) -> Term {
    arith("add", left, right)
}

fn mul(left: Term, right: Term) -> Term {
    arith("mul", left, right)
}

fn comparison(op: &str, left: Term, right: Term) -> Term {
    Term::new(BOOL, Kind::App(format!("$int.{op}"), vec![left, right]))
}

fn ge(left: Term, right: Term) -> Term {
    comparison("ge", left, right)
}

fn falsehood() -> Term {
    Term::new(BOOL, Kind::False)
}

fn accepts(goal: &Term, rule: Rule<'_>) {
    Checker::default().check(goal, rule).unwrap();
}

fn rejects(goal: &Term, rule: Rule<'_>) {
    match Checker::default().check(goal, rule) {
        Err(Failure::Invalid(reason)) => assert!(!reason.is_empty()),
        result => panic!("expected invalid arithmetic, got {result:?}"),
    }
}

#[test]
fn reflect_signed_constants_and_polynomial_identities() {
    let large = int("18446744073709551616");
    let negative = int("-18446744073709551616");
    accepts(&Term::eq(add(large, negative), int("0")), Rule::Norm);

    let x = local("x", "Int");
    let x1 = add(x.clone(), int("1"));
    let square = mul(x1.clone(), x1);
    let rhs = add(
        mul(x.clone(), x.clone()),
        add(mul(int("2"), x.clone()), int("1")),
    );
    accepts(&Term::eq(square.clone(), rhs), Rule::Norm);
    rejects(&Term::eq(square, mul(x.clone(), x)), Rule::Norm);
}

#[test]
fn lower_bounds_respect_strictness_and_polarity() {
    let x = local("x", "Int");
    accepts(
        &comparison("lt", add(x.clone(), int("-1")), x.clone()),
        Rule::Norm,
    );
    rejects(&comparison("lt", x.clone(), x.clone()), Rule::Norm);
    let bound = comparison("le", x.clone(), int("5"));
    let negated = Term::negate(bound);
    accepts(&ge(x.clone(), int("6")), Rule::Lin(vec![("1", &negated)]));
    rejects(&ge(x.clone(), int("7")), Rule::Lin(vec![("1", &negated)]));
    let strict = comparison("gt", int("5"), x.clone());
    let negated = Term::negate(strict);
    accepts(&ge(x, int("5")), Rule::Lin(vec![("1", &negated)]));
}

#[test]
fn weighted_sum_equality_and_weakening() {
    let x = local("x", "Int");
    let y = local("y", "Int");
    let x_bound = ge(x.clone(), int("3"));
    let y_bound = ge(y.clone(), int("4"));
    let sum = add(x.clone(), mul(int("2"), y.clone()));
    let rows = || Rule::Lin(vec![("1", &x_bound), ("2", &y_bound)]);
    accepts(&ge(sum.clone(), int("11")), rows());
    accepts(&ge(sum.clone(), int("10")), rows());
    rejects(&ge(sum.clone(), int("12")), rows());
    rejects(&Term::eq(sum, int("11")), rows());
    rejects(&ge(x.clone(), int("3")), Rule::Lin(vec![("-1", &x_bound)]));
    let fact = Term::eq(x.clone(), y);
    let result = Term::eq(mul(int("-3"), x), mul(int("-3"), local("y", "Int")));
    accepts(&result, Rule::Lin(vec![("-3", &fact)]));
    rejects(&result, Rule::Lin(vec![("-4", &fact)]));
}

#[test]
fn contradictions_require_a_constant_impossible_result() {
    let x = local("x", "Int");
    let lower = ge(x.clone(), int("3"));
    let upper = comparison("le", x, int("2"));
    accepts(&falsehood(), Rule::Lin(vec![("1", &lower), ("1", &upper)]));
    rejects(&falsehood(), Rule::Lin(vec![("1", &lower)]));
    accepts(
        &falsehood(),
        Rule::Lin(vec![("1", &Term::eq(int("1"), int("0")))]),
    );
    rejects(
        &falsehood(),
        Rule::Lin(vec![("0", &Term::eq(int("1"), int("0")))]),
    );
    rejects(&falsehood(), Rule::Norm);
}

#[test]
fn round_checks_signed_ceiling_and_divisor() {
    let x = local("x", "Int");
    let twice = mul(int("2"), x.clone());
    let negative = ge(twice.clone(), int("-2"));
    accepts(&ge(x.clone(), int("-1")), Rule::Round(&negative, "2"));
    rejects(&ge(x.clone(), int("0")), Rule::Round(&negative, "2"));
    rejects(&ge(x.clone(), int("-1")), Rule::Round(&negative, "0"));
    rejects(&ge(x.clone(), int("-1")), Rule::Round(&negative, "-2"));
    rejects(&ge(x.clone(), int("-1")), Rule::Round(&negative, "3"));

    let odd_negative = ge(twice.clone(), int("-3"));
    accepts(&ge(x.clone(), int("-1")), Rule::Round(&odd_negative, "2"));
    let parity = Term::eq(twice, int("1"));
    let lower = ge(x.clone(), int("1"));
    let upper = comparison("le", x, int("0"));
    accepts(&lower, Rule::Round(&parity, "2"));
    accepts(&upper, Rule::Round(&parity, "2"));
    accepts(&falsehood(), Rule::Lin(vec![("1", &lower), ("1", &upper)]));
}

#[test]
fn nonlinear_rules_replay_without_sign_search() {
    let x = local("x", "Int");
    let y = local("y", "Int");
    let x2 = add(x.clone(), int("-2"));
    let y3 = add(y.clone(), int("-3"));
    let lx = ge(x.clone(), int("2"));
    let ly = ge(y.clone(), int("3"));
    let product = ge(mul(x2, y3), int("0"));
    accepts(&product, Rule::Product(&lx, &ly));
    let conclusion = ge(mul(x.clone(), y.clone()), int("6"));
    accepts(
        &conclusion,
        Rule::Lin(vec![("1", &product), ("3", &lx), ("2", &ly)]),
    );

    let square = ge(mul(x.clone(), x.clone()), int("0"));
    accepts(&square, Rule::Square(&x));
    rejects(&square, Rule::Square(&y));
    rejects(&conclusion, Rule::Round(&conclusion, "1"));
    rejects(&conclusion, Rule::Product(&lx, &y));

    let eq = Term::eq(x.clone(), y.clone());
    let scaled = Term::eq(mul(x.clone(), x.clone()), mul(x.clone(), y));
    accepts(&scaled, Rule::Scale(&eq, &x));
    rejects(&scaled, Rule::Scale(&lx, &x));

    let upper = comparison("le", x.clone(), int("2"));
    accepts(&Term::eq(int("2"), x.clone()), Rule::Antisymm(&lx, &upper));
    rejects(&Term::eq(int("2"), x), Rule::Antisymm(&lx, &ly));
}

#[test]
fn opaque_atoms_use_exact_ground_typed_identity() {
    let f = |arg| Term::new("Int", Kind::App("f".into(), vec![arg]));
    let x = f(local("a", "A"));
    accepts(&Term::eq(x.clone(), f(local("a", "A"))), Rule::Norm);
    rejects(&Term::eq(x.clone(), f(local("a", "B"))), Rule::Norm);
    rejects(&Term::eq(x, f(local("b", "A"))), Rule::Norm);
    let quantified = Term::forall(
        &Param {
            name: "a".into(),
            sort: "A".into(),
        },
        Term::eq(local("a", "A"), local("a", "A")),
    );
    let f_quantified = f(quantified);
    rejects(&Term::eq(f_quantified.clone(), f_quantified), Rule::Norm);
    let nonint = local("x", "A");
    rejects(&Term::eq(nonint.clone(), nonint), Rule::Norm);
    let diseq = Term::negate(Term::eq(int("1"), int("0")));
    rejects(&diseq, Rule::Norm);
}

#[test]
fn excess_bits_terms_degree_and_work_fail_closed() {
    let huge = int(&"9".repeat(1234));
    let product = mul(huge.clone(), huge);
    let mut power = local("x", "Int");
    for _ in 0..6 {
        power = mul(power.clone(), power);
    }
    let mut many = int("1");
    for i in 0..10 {
        many = mul(many, add(local(&format!("x{i}"), "Int"), int("1")));
    }
    for term in [product, power, many] {
        let result = Checker::default().check(&Term::eq(term, int("0")), Rule::Norm);
        assert!(matches!(result, Err(Failure::Limit)));
    }
    let mut checker = Checker::default();
    checker.work.spend(999_999).unwrap();
    let identity = Term::eq(int("0"), int("0"));
    assert!(matches!(
        checker.check(&identity, Rule::Norm),
        Err(Failure::Limit)
    ));
    assert!(matches!(
        checker.check(&identity, Rule::Norm),
        Err(Failure::Limit)
    ));
}
