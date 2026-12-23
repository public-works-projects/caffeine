use super::*;
use crate::core::arithmetic::{Checker, Rule};

fn local(name: &str) -> Term {
    Term::new(INT, Kind::Local(name.into()))
}

fn remainder(convention: Convention, n: &Term, d: &Term) -> Term {
    binary(INT, convention.remainder(), n.clone(), d.clone())
}

fn identity(convention: Convention, n: &Term, d: &Term) -> Term {
    let q = binary(INT, convention.quotient(), n.clone(), d.clone());
    let product = binary(INT, "$int.mul", q, d.clone());
    let sum = binary(INT, "$int.add", product, remainder(convention, n, d));
    Term::eq(n.clone(), sum)
}

fn replay(
    convention: Convention,
    law: DivisionLaw,
    n: &Term,
    d: &Term,
    guard: Option<&Term>,
    target: &Term,
) -> Result<()> {
    Checker::default().check(target, Rule::Division(convention, &law, n, d, guard))
}

fn assert_pair(convention: Convention, n: &str, d: &str, q: &str, r: &str) {
    let n = literal(n);
    let d = literal(d);
    let quotient = binary(INT, convention.quotient(), n.clone(), d.clone());
    let remainder = remainder(convention, &n, &d);
    for (law, target) in [
        (
            DivisionLaw::Quotient(q.into(), r.into()),
            Term::eq(literal(q), quotient),
        ),
        (
            DivisionLaw::Remainder(q.into(), r.into()),
            Term::eq(remainder, literal(r)),
        ),
    ] {
        replay(convention, law, &n, &d, None, &target).unwrap();
    }
}

#[test]
fn checks_both_signed_witnesses_for_each_quadrant_and_zero_output() {
    for (n, d, trunc, floor) in [
        ("17", "5", ("3", "2"), ("3", "2")),
        ("-17", "5", ("-3", "-2"), ("-4", "3")),
        ("17", "-5", ("-3", "2"), ("-4", "-3")),
        ("-17", "-5", ("3", "-2"), ("3", "-2")),
        ("-15", "-5", ("3", "0"), ("3", "0")),
        ("0", "-5", ("0", "0"), ("0", "0")),
        ("-3", "5", ("0", "-3"), ("-1", "2")),
        ("-17", "-1", ("17", "0"), ("17", "0")),
        ("-17", "1", ("-17", "0"), ("-17", "0")),
    ] {
        assert_pair(Convention::Trunc, n, d, trunc.0, trunc.1);
        assert_pair(Convention::Floor, n, d, floor.0, floor.1);
    }
}

#[test]
fn evaluates_wide_signed_pairs_without_forming_products() {
    let max = (BigInt::from(1_u8) << 4096_usize) - 1_u8;
    assert_pair(
        Convention::Trunc,
        &(-&max).to_string(),
        &(&max - 1_u8).to_string(),
        "-1",
        "-1",
    );
    assert_pair(
        Convention::Floor,
        &max.to_string(),
        &(-(&max - 1_u8)).to_string(),
        "-2",
        &(-(&max - 2_u8)).to_string(),
    );
}

#[test]
fn refuses_a_tampered_companion_even_when_the_row_uses_only_the_other_value() {
    let n = literal("-17");
    let d = literal("5");
    for (convention, q, r) in [
        (Convention::Trunc, "-3", "-2"),
        (Convention::Floor, "-4", "3"),
    ] {
        let quotient = binary(INT, convention.quotient(), n.clone(), d.clone());
        let remainder = remainder(convention, &n, &d);
        for (law, target) in [
            (
                DivisionLaw::Quotient(q.into(), "0".into()),
                Term::eq(literal(q), quotient),
            ),
            (
                DivisionLaw::Remainder("0".into(), r.into()),
                Term::eq(remainder, literal(r)),
            ),
        ] {
            assert!(matches!(
                replay(convention, law, &n, &d, None, &target),
                Err(Failure::Invalid(_))
            ));
        }
    }
}

#[test]
fn accepts_only_the_selected_conventions_identity_and_never_licenses_zero() {
    let n = local("n");
    let d = local("d");
    let zero = literal("0");
    let nonzero = Term::negate(Term::eq(d.clone(), zero.clone()));
    let false_guard = Term::negate(Term::eq(zero.clone(), zero.clone()));
    for (convention, other) in [
        (Convention::Trunc, Convention::Floor),
        (Convention::Floor, Convention::Euclid),
    ] {
        let right = identity(convention, &n, &d);
        replay(
            convention,
            DivisionLaw::Identity,
            &n,
            &d,
            Some(&nonzero),
            &right,
        )
        .unwrap();
        let wrong = identity(other, &n, &d);
        assert!(matches!(
            replay(
                convention,
                DivisionLaw::Identity,
                &n,
                &d,
                Some(&nonzero),
                &wrong
            ),
            Err(Failure::Invalid(_))
        ));
        let at_zero = identity(convention, &n, &zero);
        for guard in [None, Some(&false_guard)] {
            assert!(matches!(
                replay(
                    convention,
                    DivisionLaw::Identity,
                    &n,
                    &zero,
                    guard,
                    &at_zero
                ),
                Err(Failure::Invalid(_))
            ));
        }
    }
}

#[test]
fn floor_selects_each_bound_by_the_literal_or_guarded_divisor_sign() {
    let n = local("n");
    for (d, guard, negative) in [
        (literal("5"), false, false),
        (literal("-5"), false, true),
        (local("d"), true, false),
        (local("d"), true, true),
    ] {
        let c = Convention::Floor;
        let r = remainder(c, &n, &d);
        let (lower, upper, sign) = if negative {
            (
                binary(BOOL, "$int.lt", d.clone(), r.clone()),
                binary(BOOL, "$int.le", r, literal("0")),
                binary(BOOL, "$int.lt", d.clone(), literal("0")),
            )
        } else {
            (
                binary(BOOL, "$int.le", literal("0"), r.clone()),
                binary(BOOL, "$int.lt", r, d.clone()),
                binary(BOOL, "$int.gt", d.clone(), literal("0")),
            )
        };
        replay(
            c,
            DivisionLaw::Lower,
            &n,
            &d,
            guard.then_some(&sign),
            &lower,
        )
        .unwrap();
        replay(
            c,
            DivisionLaw::Upper,
            &n,
            &d,
            guard.then_some(&sign),
            &upper,
        )
        .unwrap();
        let nonzero = Term::negate(Term::eq(d.clone(), literal("0")));
        for (law, target) in [(DivisionLaw::Lower, lower), (DivisionLaw::Upper, upper)] {
            let error = replay(c, law, &n, &d, Some(&nonzero), &target);
            assert!(
                matches!(error, Err(Failure::Invalid(reason)) if reason.contains("strict sign"))
            );
        }
    }
}

#[test]
fn floor_with_negative_divisor_rejects_the_euclidean_interval() {
    let n = local("n");
    let d = literal("-5");
    let c = Convention::Floor;
    let r = remainder(c, &n, &d);
    let lower = binary(BOOL, "$int.le", literal("0"), r.clone());
    let upper = binary(BOOL, "$int.lt", r, literal("5"));
    for (law, target) in [(DivisionLaw::Lower, lower), (DivisionLaw::Upper, upper)] {
        assert!(matches!(
            replay(c, law, &n, &d, None, &target),
            Err(Failure::Invalid(_))
        ));
    }
}

#[test]
fn truncation_rejects_bounds_even_with_a_checked_divisor_sign() {
    let n = literal("17");
    let d = literal("5");
    let c = Convention::Trunc;
    let r = remainder(c, &n, &d);
    let sign = binary(BOOL, "$int.lt", literal("0"), d.clone());
    let lower = binary(BOOL, "$int.le", literal("0"), r.clone());
    let upper = binary(BOOL, "$int.lt", r, d.clone());
    for (law, target) in [(DivisionLaw::Lower, lower), (DivisionLaw::Upper, upper)] {
        for guard in [None, Some(&sign)] {
            let error = replay(c, law.clone(), &n, &d, guard, &target);
            assert!(
                matches!(error, Err(Failure::Invalid(reason)) if reason.contains("dividend sign"))
            );
        }
    }
}

#[test]
fn polynomial_replay_keeps_every_division_rank_opaque_and_distinct() {
    let n = literal("-17");
    let d = literal("5");
    let terms = [Convention::Euclid, Convention::Trunc, Convention::Floor]
        .into_iter()
        .flat_map(|c| [c.quotient(), c.remainder()])
        .map(|rank| binary(INT, rank, n.clone(), d.clone()))
        .collect::<Vec<_>>();
    let mut checker = Checker::default();
    for (i, left) in terms.iter().enumerate() {
        checker
            .check(&Term::eq(left.clone(), left.clone()), Rule::Norm)
            .unwrap();
        for right in &terms[i + 1..] {
            assert!(matches!(
                checker.check(&Term::eq(left.clone(), right.clone()), Rule::Norm),
                Err(Failure::Invalid(_))
            ));
        }
    }
}
