use super::*;
use crate::core::BOOL;
use crate::core::arithmetic::{Checker, Conversion, normalize::INT};

fn app(sort: &str, head: &str, args: Vec<Term>) -> Term {
    Term::new(sort, Kind::App(head.into(), args))
}

fn literal(value: &str) -> Term {
    app(REAL, &format!("$real.{value}"), vec![])
}

fn local(sort: &str, name: &str) -> Term {
    Term::new(sort, Kind::Local(name.into()))
}

fn binary(head: &str, a: Term, b: Term) -> Term {
    app(REAL, head, vec![a, b])
}

fn div(a: Term, b: Term) -> Term {
    binary("$real.div", a, b)
}

fn norm(left: Term, right: Term) -> Result<()> {
    Checker::default().check(&Term::eq(left, right), Rule::Norm)
}

#[test]
fn coefficients_use_the_exact_reciprocal_after_denominator_cancellation() {
    let x = local(REAL, "x");
    let y = local(REAL, "y");
    let cancel = binary(
        "$real.add",
        y.clone(),
        binary("$real.mul", literal("-1/1"), y.clone()),
    );
    let denominator = binary("$real.add", cancel, literal("-2/1"));
    let sum = binary("$real.add", x.clone(), y.clone());
    let scaled = binary(
        "$real.add",
        binary("$real.mul", literal("-1/2"), x),
        binary("$real.mul", literal("-1/2"), y),
    );
    norm(div(sum, denominator), scaled).unwrap();
    norm(div(literal("-7/10"), literal("-7/3")), literal("3/10")).unwrap();
}

#[test]
fn zero_division_checks_groundness_and_unknowns_remain_exact_atoms() {
    let x = local(REAL, "x");
    let y = local(REAL, "y");
    let zero = binary(
        "$real.add",
        y.clone(),
        binary("$real.mul", literal("-1/1"), y.clone()),
    );
    norm(div(x.clone(), zero), literal("0/1")).unwrap();
    let malformed = Term::new(REAL, Kind::Bound(0));
    assert!(norm(div(malformed, literal("0/1")), literal("0/1")).is_err());
    let quotient = div(x.clone(), y.clone());
    norm(quotient.clone(), quotient.clone()).unwrap();
    assert!(norm(binary("$real.mul", quotient, y), x.clone()).is_err());
    assert!(norm(div(x.clone(), x), literal("1/1")).is_err());
}

#[test]
fn closed_quotients_remain_exact_inputs_for_floor_tightening_and_integrality() {
    let frac = div(literal("-13/1"), div(literal("20/1"), literal("2/1")));
    let floor = app(INT, "$mixed.floor", vec![frac.clone()]);
    norm(floor, app(INT, "$int.-2", vec![])).unwrap();

    let n = local(INT, "n");
    let embed = app(REAL, EMBED, vec![n.clone()]);
    let fact = app(BOOL, "$real.gt", vec![embed, frac.clone()]);
    let lower = app(BOOL, "$int.ge", vec![n, app(INT, "$int.-1", vec![])]);
    Checker::default()
        .check(&lower, Rule::Conversion(Conversion::Tighten(&fact)))
        .unwrap();
    let integral = app(BOOL, "$mixed.is_integer", vec![frac]);
    Checker::default()
        .check(
            &Term::negate(integral),
            Rule::Conversion(Conversion::Integral(None)),
        )
        .unwrap();
    let zero = app(
        INT,
        "$mixed.floor",
        vec![div(literal("-7/1"), literal("0/1"))],
    );
    norm(zero, app(INT, "$int.0", vec![])).unwrap();
}
