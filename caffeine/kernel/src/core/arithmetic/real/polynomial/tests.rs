use super::*;
use num_bigint::BigInt;

fn coefficient(text: &str, work: &mut Budget) -> Rational {
    Rational::parse(text, work).unwrap()
}

fn scaled(id: usize, weight: &str, work: &mut Budget) -> Polynomial {
    let mut result = Polynomial::default();
    let weight = coefficient(weight, work);
    result
        .add_scaled(Polynomial::atom(id), &weight, work)
        .unwrap();
    result
}

#[test]
fn exact_sums_cancel_and_omit_zero_monomials() {
    let mut work = Budget::new(10_000);
    let mut sum = Polynomial::constant(coefficient("0.1", &mut work));
    sum.sum(
        Polynomial::constant(coefficient("0.2", &mut work)),
        &mut work,
    )
    .unwrap();
    sum.sum(scaled(5, "1/3", &mut work), &mut work).unwrap();
    sum.difference(scaled(5, "2/6", &mut work), &mut work)
        .unwrap();
    assert_eq!(sum.constant_sign(), Some(Sign::Plus));
    let expected = Polynomial::constant(coefficient("0.3", &mut work));
    assert_eq!(
        sum.compare(&expected, false, &mut work).unwrap(),
        Some(Ordering::Equal)
    );
    sum.difference(expected, &mut work).unwrap();
    assert_eq!(sum.constant_sign(), Some(Sign::NoSign));
    assert!(sum.0.is_empty());

    let zero = Rational::zero();
    sum.add_scaled(Polynomial::atom(3), &zero, &mut work)
        .unwrap();
    assert!(sum.0.is_empty());
}

#[test]
fn product_merges_factor_multisets_and_cancels_cross_terms() {
    let mut work = Budget::new(10_000);
    let mut left = Polynomial::atom(5);
    left.sum(scaled(2, "1/2", &mut work), &mut work).unwrap();
    let mut right = Polynomial::atom(5);
    right
        .difference(scaled(2, "1/2", &mut work), &mut work)
        .unwrap();
    let product = left.product(&right, &mut work).unwrap();
    let coefficients: Vec<_> = product
        .0
        .iter()
        .map(|(key, value)| (key.as_slice(), value.to_string()))
        .collect();
    assert_eq!(
        coefficients,
        [
            ([2, 2].as_slice(), "-1/4".into()),
            ([5, 5].as_slice(), "1/1".into()),
        ]
    );
    assert_eq!(product.constant_sign(), None);
    let xy = Polynomial::atom(2)
        .product(&Polynomial::atom(5), &mut work)
        .unwrap();
    let yx = Polynomial::atom(5)
        .product(&Polynomial::atom(2), &mut work)
        .unwrap();
    assert_eq!(
        xy.compare(&yx, false, &mut work).unwrap(),
        Some(Ordering::Equal)
    );
    assert_eq!(xy.compare(&product, false, &mut work).unwrap(), None);
}

#[test]
fn comparison_reverses_coefficients_and_separates_residual() {
    let mut work = Budget::new(10_000);
    let mut left = scaled(3, "1/2", &mut work);
    left.sum(
        Polynomial::constant(coefficient("2/3", &mut work)),
        &mut work,
    )
    .unwrap();
    let mut right = scaled(3, "-1/2", &mut work);
    right
        .sum(
            Polynomial::constant(coefficient("-1/3", &mut work)),
            &mut work,
        )
        .unwrap();
    assert_eq!(left.compare(&right, false, &mut work).unwrap(), None);
    assert_eq!(
        left.compare(&right, true, &mut work).unwrap(),
        Some(Ordering::Greater)
    );
    assert_eq!(
        left.compare(&scaled(3, "-1/4", &mut work), true, &mut work)
            .unwrap(),
        None
    );
    right.negate(&mut work).unwrap();
    assert_eq!(
        left.compare(&right, false, &mut work).unwrap(),
        Some(Ordering::Greater)
    );

    let zero = Polynomial::default();
    let positive = Polynomial::constant(coefficient("1/3", &mut work));
    assert_eq!(
        positive.compare(&zero, false, &mut work).unwrap(),
        Some(Ordering::Greater)
    );
    assert_eq!(
        zero.compare(&positive, true, &mut work).unwrap(),
        Some(Ordering::Greater)
    );
    assert_eq!(zero.compare(&right, false, &mut work).unwrap(), None);
    assert_eq!(right.compare(&zero, false, &mut work).unwrap(), None);
}

#[test]
fn comparison_does_not_require_a_representable_constant_difference() {
    let mut work = Budget::new(1_000_000);
    let d = BigInt::from(1) << 3000;
    let a = Rational::fraction(1.into(), d, &mut work).unwrap();
    let b = Rational::fraction(1.into(), a.denominator() + 1, &mut work).unwrap();
    let mut left = Polynomial::constant(a);
    let right = Polynomial::constant(b);
    assert_eq!(
        left.compare(&right, false, &mut work).unwrap(),
        Some(Ordering::Greater)
    );
    let previous = work.remaining();
    assert!(matches!(
        left.difference(right, &mut work),
        Err(Failure::Limit)
    ));
    assert!(left.0.is_empty());
    assert!(work.remaining() < previous);
}

#[test]
fn degree_and_table_caps_fail_without_a_partial_result() {
    let mut work = Budget::new(1_000_000);
    let atom = Polynomial::atom(1);
    let mut power = Polynomial::constant(Rational::one());
    for degree in 1..=MAX_DEGREE {
        power = power.product(&atom, &mut work).unwrap();
        assert_eq!(power.0.first_key_value().unwrap().0.len(), degree);
    }
    assert!(matches!(
        power.product(&atom, &mut work),
        Err(Failure::Limit)
    ));

    let mut full = Polynomial::default();
    for id in 0..MAX_MONOMIALS {
        full.sum(Polynomial::atom(id), &mut work).unwrap();
    }
    full.difference(Polynomial::atom(0), &mut work).unwrap();
    full.sum(Polynomial::atom(MAX_MONOMIALS), &mut work)
        .unwrap();
    assert_eq!(full.0.len(), MAX_MONOMIALS);
    assert!(matches!(
        full.sum(Polynomial::atom(0), &mut work),
        Err(Failure::Limit)
    ));
    assert!(full.0.is_empty());
}

#[test]
fn exhausted_work_drops_incomplete_accumulators_and_preserves_the_debit() {
    let mut other = Polynomial::atom(1);
    other
        .sum(Polynomial::atom(2), &mut Budget::new(100))
        .unwrap();
    let mut value = Polynomial::default();
    let mut work = Budget::new(4);
    assert!(matches!(value.sum(other, &mut work), Err(Failure::Limit)));
    assert_eq!(work.remaining(), 0);
    assert!(value.0.is_empty());

    let mut signed = Polynomial::atom(1);
    assert!(matches!(signed.negate(&mut work), Err(Failure::Limit)));
    assert!(signed.0.is_empty());

    let mut same = Budget::new(0);
    let atom = Polynomial::atom(1);
    assert!(matches!(
        atom.compare(&atom, false, &mut same),
        Err(Failure::Limit)
    ));
    assert!(matches!(
        atom.product(&atom, &mut same),
        Err(Failure::Limit)
    ));
}
