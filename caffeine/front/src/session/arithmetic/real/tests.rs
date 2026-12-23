use super::*;
use crate::parser::parse;
use caffeine_kernel::close_cases;

fn scope() -> Obligation {
    let doc = parse("spec demo(x: Real, y: Real) { x >= y }\nproof demo { close }").unwrap();
    close_cases(&doc.decls, "demo").unwrap().remove(0).goal
}

fn name(value: &str) -> Expr {
    Expr::Name(value.into())
}

fn binary(op: &str, a: Expr, b: Expr) -> Expr {
    Expr::App(format!("$real.{op}"), vec![a, b])
}

#[test]
fn exact_signed_division_scales_a_real_polynomial() {
    let scope = scope();
    let square = binary("mul", name("x"), name("x"));
    let denominator = binary("div", name("$real.-2/1"), name("$real.3/1"));
    let expression = binary("div", square, denominator);
    let result = polynomial(&scope, &expression, 16).unwrap();
    let expected = Polynomial([(vec!["x".into(), "x".into()], (-3).into())].into());
    assert_eq!(result.poly, expected);
    assert_eq!(result.denominator, 2.into());
}

#[test]
fn zero_completion_and_symbolic_opacity_do_not_consult_divisor_guards() {
    let mut scope = scope();
    scope
        .hypotheses
        .insert("guard".into(), binary("gt", name("y"), name("$real.0/1")));
    let symbolic = binary("div", name("x"), name("y"));
    let result = polynomial(&scope, &symbolic, 16).unwrap();
    assert_eq!(result.poly, Polynomial::atom("divReal(x, y)".into()));

    let zero = binary("div", symbolic, name("$real.0/1"));
    scope.goal = Expr::Eq(Box::new(zero), Box::new(name("$real.0/1")));
    let proof = propose(&scope, &[], "value").unwrap();
    assert_eq!(
        proof,
        ["arith value: (divReal(divReal(x, y), 0.0) = 0.0) by norm"]
    );
}

#[test]
fn source_rendering_preserves_decimal_literality_and_retains_explicit_division() {
    let scope = scope();
    assert_eq!(rendered(&scope, &name("$real.1/2")).as_deref(), Some("0.5"));
    let division = binary("div", name("$real.1/1"), name("$real.2/1"));
    assert_eq!(
        rendered(&scope, &division).as_deref(),
        Some("divReal(1.0, 2.0)")
    );
}

#[test]
fn zero_completion_does_not_expand_the_numerator_polynomial() {
    let scope = scope();
    let mut numerator = name("x");
    for _ in 0..5 {
        numerator = binary("mul", numerator, name("x"));
    }
    assert!(polynomial(&scope, &numerator, 16).is_none());
    let quotient = binary("div", numerator, name("$real.0/1"));
    let zero = polynomial(&scope, &quotient, 16).unwrap();
    assert_eq!(zero.poly, Polynomial::default());
    assert_eq!(zero.denominator, 1.into());
    let invalid = binary("div", name("$int.1"), name("$real.0/1"));
    assert!(polynomial(&scope, &invalid, 16).is_none());
}
