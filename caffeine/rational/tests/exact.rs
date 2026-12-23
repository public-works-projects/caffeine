//! Independent controls for RR-COEFF. The oracle never calls the limb evaluator.
#![forbid(unsafe_code)]

use caffeine_rational::{Budget, Error, Rational};
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::cmp::Ordering;

#[path = "exact/limits.rs"]
mod limits;

const BUDGET: usize = 1_000_000;
const STRESS: usize = 50_000_000;

fn ratio(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Rational {
    Rational::fraction(n.into(), d.into(), &mut Budget::new(STRESS)).unwrap()
}

fn assert_oracle(actual: &Rational, n: &BigInt, d: &BigInt) {
    let numerator = actual.numerator();
    let denominator = actual.denominator();
    assert_eq!(denominator.sign(), Sign::Plus);
    assert!(numerator.bits() <= 4096 && denominator.bits() <= 4096);
    assert_eq!(numerator * d, n * denominator);
    assert!(numerator.gcd(denominator).is_one());
    if numerator.is_zero() {
        assert!(denominator.is_one());
    }
    assert_eq!(actual.to_string(), format!("{numerator}/{denominator}"));
}

#[test]
fn integer_fraction_and_decimal_spellings_have_one_exact_value() {
    for (input, n, d) in [
        ("00042", 42, 1),
        ("-042", -42, 1),
        ("-0", 0, 1),
        ("-000/010", 0, 1),
        ("-0.000", 0, 1),
        ("0002/0006", 1, 3),
        ("-0002/0006", -1, 3),
        ("0.1", 1, 10),
        ("-002.500", -5, 2),
        ("0.000100", 1, 10_000),
        ("007.000", 7, 1),
    ] {
        let value = Rational::parse(input, &mut Budget::new(BUDGET)).unwrap();
        assert_oracle(&value, &n.into(), &d.into());
        let reopened = Rational::parse(&value.to_string(), &mut Budget::new(BUDGET)).unwrap();
        assert_eq!(value, reopened, "literal {input:?}");
    }
}

#[test]
fn rejects_incomplete_and_malformed_literals_instead_of_parsing_a_prefix() {
    for input in [
        "", "-", "+1", "--1", "-+1", "- 1", " 1", "1 ", "1\n", "1 0", "1\0", ".5", "-.5", "0.",
        "1.0.0", "1e2", "1_000", "١", "１", "1/", "/1", "1//2", "1/2/3", "1/2.0", "1.0/2", "1/-2",
        "1/+2", "1/ 2", "1/2x", "1/0", "0/0", "-0/000",
    ] {
        assert_eq!(
            Rational::parse(input, &mut Budget::new(BUDGET)),
            Err(Error::Invalid),
            "literal {input:?}"
        );
    }
    for (n, d) in [(0, 0), (5, 0), (0, -5), (-7, -1)] {
        assert_eq!(
            Rational::fraction(n.into(), d.into(), &mut Budget::new(BUDGET)),
            Err(Error::Invalid)
        );
    }
}

fn sample(state: &mut u64) -> i64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    i64::from((*state >> 32) as u32)
}

#[test]
fn compares_sums_and_products_against_unreduced_cross_products() {
    let mut state = 19;
    for _ in 0..256 {
        let a = BigInt::from(sample(&mut state) % 200_001 - 100_000);
        let b = BigInt::from(sample(&mut state) % 100_000 + 1);
        let c = BigInt::from(sample(&mut state) % 200_001 - 100_000);
        let d = BigInt::from(sample(&mut state) % 100_000 + 1);
        let x = ratio(a.clone(), b.clone());
        let y = ratio(c.clone(), d.clone());
        assert_oracle(&x, &a, &b);
        assert_oracle(&y, &c, &d);

        let mut work = Budget::new(BUDGET);
        let sum = x.add(&y, &mut work).unwrap();
        let product = x.mul(&y, &mut work).unwrap();
        assert_eq!(x.compare(&y, &mut work).unwrap(), (&a * &d).cmp(&(&c * &b)));
        let den = &b * &d;
        assert_oracle(&sum, &(&a * &d + &c * &b), &den);
        assert_oracle(&product, &(&a * &c), &den);
    }
}

#[test]
fn consuming_negation_preserves_canonical_zero_and_exact_magnitude() {
    let mut work = Budget::new(BUDGET);
    for (n, d) in [(3, 10), (-17, 5), (0, 19)] {
        let value = ratio(n, d);
        let negative = value.clone().negate(&mut work).unwrap();
        assert_oracle(&negative, &(-n).into(), &d.into());
        assert_eq!(negative.negate(&mut work).unwrap(), value);
    }
    assert_eq!(ratio(5, 7).negate(&mut Budget::new(0)), Err(Error::Limit));
    assert_eq!(
        ratio(0, 1).compare(&ratio(0, 29), &mut work),
        Ok(Ordering::Equal)
    );
}

#[test]
fn exact_decimal_arithmetic_cancels_and_preserves_signed_values() {
    let mut work = Budget::new(BUDGET);
    let a = Rational::parse("0.1", &mut work).unwrap();
    let b = Rational::parse("0.2", &mut work).unwrap();
    let minus_three_tenths = Rational::parse("-3/10", &mut work).unwrap();
    let sum = a.add(&b, &mut work).unwrap();
    assert_eq!(sum, ratio(3, 10));
    assert_eq!(
        sum.add(&minus_three_tenths, &mut work).unwrap(),
        ratio(0, 1)
    );
    assert_eq!(
        sum.mul(&minus_three_tenths, &mut work).unwrap(),
        ratio(-9, 100)
    );
    assert_eq!(
        ratio(-5, 1).mul(&ratio(0, 19), &mut work).unwrap(),
        ratio(0, 1)
    );
}

#[test]
fn exact_quotient_agrees_with_cross_products_and_totalizes_zero() {
    let mut state = 31;
    for _ in 0..256 {
        let a = BigInt::from(sample(&mut state) % 2001 - 1000);
        let b = BigInt::from(sample(&mut state) % 1000 + 1);
        let c = BigInt::from(sample(&mut state) % 2001 - 1000);
        let d = BigInt::from(sample(&mut state) % 1000 + 1);
        let x = ratio(a.clone(), b.clone());
        let y = ratio(c.clone(), d.clone());
        let quotient = x.div(&y, &mut Budget::new(BUDGET)).unwrap();
        if c.is_zero() {
            assert_eq!(quotient, Rational::zero());
        } else {
            assert_oracle(&quotient, &(a * d), &(b * c));
        }
    }
    for x in [ratio(-2, 3), Rational::zero(), ratio(7, 11)] {
        assert_eq!(
            x.div(&Rational::zero(), &mut Budget::new(1)),
            Ok(Rational::zero())
        );
        assert_eq!(
            x.div(&Rational::zero(), &mut Budget::new(0)),
            Err(Error::Limit)
        );
    }
}
