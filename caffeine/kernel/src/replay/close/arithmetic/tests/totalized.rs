use super::*;
use crate::syntax::{DivisionLaw, DivisionStep, division::Convention};

#[test]
fn zero_laws_use_an_earlier_public_whole_equality() {
    let mut theory = theory();
    theory
        .env
        .declare(
            &Decl {
                sort_params: vec![],
                name: "$int.div".into(),
                pos: POS,
                kind: binary("Int"),
            },
            |_| false,
        )
        .unwrap();
    let mut scope = scope(&theory);
    let zero = name("$int.0");
    let equality = equal(zero.clone(), name("y"));
    let fact = lower(&scope, &equality);
    scope.proofs.insert("divisor_zero".into(), fact.clone());
    let mut checker = Arithmetic::new(&Term::negate(fact.clone()));
    let private = step("private", equality, lin("1", "@goal"));
    assert!(checker.check(&scope, &[], &private).is_ok());
    assert!(checker.depends_on_goal("private"));

    let claim = equal(app("$int.div", name("x"), name("y")), zero);
    let applications = [Some(fact), None];
    let use_guard = |label: &str, reference: &str| {
        step(
            label,
            claim.clone(),
            A::Division(Box::new(DivisionStep {
                convention: Convention::Euclid,
                law: DivisionLaw::ZeroQuotient,
                dividend: name("x"),
                divisor: name("y"),
                guard: Some(reference.into()),
            })),
        )
    };
    for (label, source) in [
        ("missing", "later"),
        ("leak", "private"),
        ("goal_guard", "@goal"),
        ("partial_use", "@2"),
        ("inequality", "nonnegative_y"),
    ] {
        assert!(
            checker
                .check(&scope, &applications, &use_guard(label, source))
                .is_err(),
            "{source}"
        );
    }
    for (label, source) in [("named", "divisor_zero"), ("whole_use", "@1")] {
        assert!(
            checker
                .check(&scope, &applications, &use_guard(label, source))
                .is_ok(),
            "{source}"
        );
        assert!(!checker.depends_on_goal(label));
    }
}
