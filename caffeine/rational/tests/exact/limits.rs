use super::*;

fn maximum() -> BigInt {
    (BigInt::one() << 4096_usize) - 1_u32
}

#[test]
fn checks_constructor_and_literal_component_widths_before_reduction() {
    let max = maximum();
    let over = &max + 1_u32;
    let mut work = Budget::new(STRESS);
    assert_eq!(
        Rational::fraction(-&over, over.clone(), &mut work),
        Err(Error::Limit)
    );
    assert_eq!(
        Rational::fraction(over.clone(), BigInt::one(), &mut work),
        Err(Error::Limit)
    );
    assert_eq!(
        Rational::fraction(BigInt::zero(), over.clone(), &mut work),
        Err(Error::Limit)
    );
    assert_eq!(
        Rational::parse(&format!("-{over}/{over}"), &mut work),
        Err(Error::Limit)
    );
    assert_eq!(
        Rational::parse(&format!("0/{over}"), &mut work),
        Err(Error::Limit)
    );

    let text = format!("-{max}/{}", &max - 1_u32);
    let accepted = Rational::parse(&text, &mut work).unwrap();
    assert_eq!(accepted.numerator().bits(), 4096);
    assert_eq!(accepted.denominator().bits(), 4096);
    assert_eq!(accepted.to_string(), text);
}

#[test]
fn decimal_places_and_literal_digit_limits_apply_to_the_written_input() {
    let mut work = Budget::new(STRESS);
    let last_place = format!("0.{}1", "0".repeat(1232));
    let value = Rational::parse(&last_place, &mut work).unwrap();
    let pow = BigInt::from(10_u32).pow(1233);
    assert_oracle(&value, &BigInt::one(), &pow);
    assert_eq!(value.denominator().bits(), 4096);
    assert_eq!(
        Rational::parse(&"0".repeat(1234), &mut work).unwrap(),
        ratio(0, 1)
    );
    for input in [
        "0".repeat(1235),
        format!("0/{}1", "0".repeat(1234)),
        format!("0.{}", "0".repeat(1234)),
    ] {
        assert_eq!(Rational::parse(&input, &mut work), Err(Error::Limit));
    }
}

#[test]
fn reduction_can_save_products_and_sums_at_the_wide_frontier() {
    let max = maximum();
    let den = &max - 1_u32;
    let x = ratio(max.clone(), den.clone());
    let y = ratio(den.clone(), max.clone());
    let neg = ratio(-&max, den.clone());
    let mut work = Budget::new(STRESS);
    assert_eq!(x.mul(&y, &mut work).unwrap(), ratio(1, 1));
    assert_eq!(x.add(&neg, &mut work).unwrap(), ratio(0, 1));
    let almost = ratio(&den - 1_u32, den.clone());
    let double = almost.add(&almost, &mut work).unwrap();
    // The unreduced numerator from cross multiplication has 8193 bits.
    assert_eq!(((&den - 1_u32) * &den * 2_u32).bits(), 8193);
    assert_eq!(double.numerator(), &(&den - 1_u32));
    assert_eq!(double.denominator(), &(den / 2_u32));
}

#[test]
fn publication_refuses_oversized_reduced_results() {
    let max = maximum();
    let mut work = Budget::new(STRESS);
    let n = ratio(max.clone(), 1);
    assert_eq!(n.mul(&n, &mut work), Err(Error::Limit));
    let x = ratio(1, max.clone());
    let y = ratio(1, &max - 2_u32);
    assert_eq!(x.mul(&y, &mut work), Err(Error::Limit));

    let a = ratio(&max - 1_u32, max.clone());
    let b = ratio(&max - 3_u32, max - 2_u32);
    assert_eq!(a.add(&b, &mut work), Err(Error::Limit));
}

#[test]
fn quotient_reduction_and_integral_decimal_readback_reach_the_width_boundary() {
    let max = maximum();
    let x = ratio(-&max, &max - 1_u32);
    let (quotient, _) = budget_edge(|work| x.div(&x, work));
    assert_eq!(quotient, Rational::one());
    let mut work = Budget::new(STRESS);
    let integer = ratio(max.clone(), 1);
    assert_eq!(
        Rational::parse(&format!("{max}.0"), &mut work).unwrap(),
        integer
    );
    assert_eq!(
        Rational::parse(&format!("{}.0", &max + 1_u32), &mut work),
        Err(Error::Limit)
    );
    assert_eq!(integer.div(&ratio(1, max), &mut work), Err(Error::Limit));
}

fn budget_edge<T: std::fmt::Debug + PartialEq>(
    op: impl Fn(&mut Budget) -> Result<T, Error>,
) -> (T, usize) {
    let mut generous = Budget::new(STRESS);
    let expected = op(&mut generous).unwrap();
    let spent = STRESS - generous.remaining();
    assert!(spent > 0);
    let mut exact = Budget::new(spent);
    assert_eq!(op(&mut exact).unwrap(), expected);
    assert_eq!(exact.remaining(), 0);
    let mut short = Budget::new(spent - 1);
    assert_eq!(op(&mut short), Err(Error::Limit));
    assert_eq!(short.remaining(), 0);
    (expected, spent)
}

#[test]
fn compares_8192_bit_cross_products_even_when_their_difference_cannot_publish() {
    let d = maximum() - 1_u32;
    let near_one = ratio(&d - 1_u32, d.clone());
    let slightly_smaller = ratio(&d - 2_u32, &d - 1_u32);
    let cross_left = near_one.numerator() * slightly_smaller.denominator();
    let cross_right = slightly_smaller.numerator() * near_one.denominator();
    assert_eq!(cross_left.bits(), 8192);
    assert_eq!(cross_right.bits(), 8192);
    assert_eq!(cross_left - cross_right, BigInt::one());

    let (order, _) = budget_edge(|work| near_one.compare(&slightly_smaller, work));
    assert_eq!(order, Ordering::Greater);
    let (negative, _) = budget_edge(|work| slightly_smaller.clone().negate(work));
    let mut work = Budget::new(STRESS);
    assert_eq!(
        slightly_smaller.compare(&near_one, &mut work),
        Ok(Ordering::Less)
    );
    assert_eq!(near_one.compare(&near_one, &mut work), Ok(Ordering::Equal));
    assert_eq!(negative.compare(&near_one, &mut work), Ok(Ordering::Less));
    assert_eq!(
        near_one.compare(&negative, &mut work),
        Ok(Ordering::Greater)
    );
}

#[test]
fn work_is_charged_before_success_and_shared_across_operations() {
    let text = "-123.4567000";
    let (x, parse_work) = budget_edge(|work| Rational::parse(text, work));
    let y = ratio(7, 13);
    let (_, add_work) = budget_edge(|work| x.add(&y, work));
    let (product, _) = budget_edge(|work| x.mul(&y, work));
    assert_oracle(
        &product,
        &(x.numerator() * 7_u32),
        &(x.denominator() * 13_u32),
    );

    let mut shared = Budget::new(parse_work + add_work - 1);
    assert_eq!(Rational::parse(text, &mut shared).unwrap(), x);
    assert_eq!(x.add(&y, &mut shared), Err(Error::Limit));
    assert_eq!(shared.remaining(), 0);
    assert_eq!(Rational::parse("0", &mut shared), Err(Error::Limit));
}

fn consecutive_fibonacci(index: usize) -> (BigInt, BigInt) {
    let (mut a, mut b) = (BigInt::zero(), BigInt::one());
    for _ in 0..index {
        let c = &a + &b;
        (a, b) = (b, c);
    }
    (b, a)
}

#[test]
fn meters_equal_asymmetric_and_consecutive_fibonacci_gcds() {
    let big = maximum();
    let (equal, _) = budget_edge(|work| Rational::fraction(big.clone(), big.clone(), work));
    assert_eq!(equal, ratio(1, 1));

    let dividend = -(BigInt::one() << 4095_usize) + 2_u32;
    let divisor = BigInt::from(3_u32);
    let (asymmetric, _) =
        budget_edge(|work| Rational::fraction(dividend.clone(), divisor.clone(), work));
    assert_eq!(asymmetric.numerator(), &(&dividend / &divisor));
    assert_eq!(asymmetric.denominator(), &BigInt::one());

    let (a, b) = consecutive_fibonacci(1024);
    let (scaled_a, scaled_b) = (&a * 37_u32, &b * 37_u32);
    let (fib, fib_work) =
        budget_edge(|work| Rational::fraction(scaled_a.clone(), scaled_b.clone(), work));
    assert_eq!((fib.numerator(), fib.denominator()), (&a, &b));
    assert!(fib_work >= 1024, "1024 divisions must be metered");
    assert_eq!(
        Rational::fraction(scaled_a, scaled_b, &mut Budget::new(1023)),
        Err(Error::Limit)
    );
}
