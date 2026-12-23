//! R-ARITH-02. Check the old AR-ROUND debits across a continuation as
//! well as the rule result, including costs incurred by invalid attempts.
use super::*;

const FULL: usize = 1_000_000;
const WRONG_GOAL: &str = "arithmetic result does not entail the stated conclusion";
const NONEXACT: &str = "rounding divisor must divide each variable coefficient";
const NONLINEAR: &str = "rounding requires an affine row";

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Accepted,
    Invalid(String),
    Exhausted,
}

impl From<Result<()>> for Outcome {
    fn from(result: Result<()>) -> Self {
        match result {
            Ok(()) => Self::Accepted,
            Err(Failure::Invalid(reason)) => Self::Invalid(reason),
            Err(Failure::Limit) => Self::Exhausted,
        }
    }
}

type Entry = (Vec<usize>, BigInt);
type Round = fn(&Goal, Row, &BigInt, &mut Budget) -> Result<()>;
type Step = (Outcome, usize);

fn entry(key: &[usize], value: impl Into<BigInt>) -> Entry {
    (key.to_vec(), value.into())
}

fn line(coefficient: impl Into<BigInt>, constant: impl Into<BigInt>) -> [Entry; 2] {
    [entry(&[], constant), entry(&[0], coefficient)]
}

fn polynomial(terms: &[Entry]) -> Polynomial {
    let mut out = Polynomial::default();
    let mut setup = Budget::limited(FULL);
    for (key, coefficient) in terms {
        out.add_term(key.clone(), coefficient.clone(), &mut setup)
            .unwrap();
    }
    out
}

fn inequality(terms: &[Entry]) -> Goal {
    Goal::Row(Row::lower(polynomial(terms)))
}

fn replay(
    round: Round,
    source: &[Entry],
    equal: bool,
    target: &Goal,
    divisor: &BigInt,
    allowance: usize,
) -> [Step; 2] {
    let mut work = Budget::limited(allowance);
    let row = Row {
        polynomial: polynomial(source),
        equal,
    };
    let outcome = round(target, row, divisor, &mut work).into();
    let first = (outcome, work.remaining());
    // This independent weakening needs ten units on the same budget.
    // From -3x + 5 >= 0, round by 3 and conclude -x + 2 >= 0.
    let suffix_row = Row::lower(polynomial(&line(-3, 5)));
    let suffix_goal = inequality(&line(-1, 2));
    let suffix = round(&suffix_goal, suffix_row, &3.into(), &mut work).into();
    [first, (suffix, work.remaining())]
}

fn compare(
    label: &str,
    source: &[Entry],
    equal: bool,
    target: Goal,
    divisor: impl Into<BigInt>,
    invalid: Option<&str>,
) {
    let divisor = divisor.into();
    let run = |round, allowance| replay(round, source, equal, &target, &divisor, allowance);
    let old = run(reference, FULL);
    let expected = invalid.map_or(Outcome::Accepted, |reason| Outcome::Invalid(reason.into()));
    assert_eq!(old[0].0, expected, "{label}, oracle at full budget");
    assert_eq!(
        old[1],
        (Outcome::Accepted, old[0].1 - 10),
        "{label}, oracle suffix"
    );
    assert_eq!(run(check, FULL), old, "{label}, full budget");
    let spent = FULL - old[0].1;
    let budgets = if spent <= 32 {
        (0..=spent + 11).collect::<Vec<_>>()
    } else {
        vec![0, 1, spent - 2, spent - 1, spent, spent + 9, spent + 10]
    };
    for allowance in budgets {
        assert_eq!(
            run(check, allowance),
            run(reference, allowance),
            "{label}, {allowance} units"
        );
    }
}

#[test]
fn small_signed_rows_and_constant_floor() {
    for divisor in [1_i64, 2, 3, 7] {
        for coefficient in [-6_i64, -1, 0, 1, 6] {
            for constant in [-7_i64, -1, 0, 1, 7] {
                let target = line(
                    coefficient.div_euclid(divisor),
                    constant.div_euclid(divisor),
                );
                compare(
                    &format!("({coefficient}, {constant}) / {divisor}"),
                    &line(coefficient, constant),
                    false,
                    inequality(&target),
                    divisor,
                    (coefficient % divisor != 0).then_some(NONEXACT),
                );
            }
        }
    }
}

#[test]
fn reversal_weakening_and_equality_targets() {
    let source = line(2, -1);
    let equality = Goal::Row(Row::equal(polynomial(&line(1, -1))));
    for (label, equal, target, expected) in [
        ("reversal", true, inequality(&line(-1, 0)), None),
        ("bound", false, inequality(&line(-1, 0)), Some(WRONG_GOAL)),
        ("weaker constant", false, inequality(&line(1, 0)), None),
        (
            "stronger constant",
            true,
            inequality(&line(1, -2)),
            Some(WRONG_GOAL),
        ),
        ("equality target", true, equality, Some(WRONG_GOAL)),
    ] {
        compare(label, &source, equal, target, 2, expected);
    }
    compare(
        "nondivisible equality",
        &line(-3, -1),
        true,
        inequality(&line(2, 0)),
        2,
        Some(NONEXACT),
    );
}

#[test]
fn falsehood_requires_a_negative_constant_without_atoms() {
    for (label, constant, equal, expected) in [
        ("negative constant", -1, false, None),
        ("positive equality reverses", 1, true, None),
        ("positive rounds to zero", 1, false, Some(WRONG_GOAL)),
        ("absent constant", 0, true, Some(WRONG_GOAL)),
    ] {
        compare(
            label,
            &[entry(&[], constant)],
            equal,
            Goal::False,
            2,
            expected,
        );
    }
    compare(
        "variable rules out contradiction",
        &line(2, -5),
        false,
        Goal::False,
        2,
        Some(WRONG_GOAL),
    );
}

#[test]
fn key_mismatches_and_nonlinearity_have_the_old_debit_order() {
    let two_keys = [entry(&[0], 2), entry(&[255], -2)];
    let target_with_two_keys = inequality(&[entry(&[0], 1), entry(&[255], -1)]);
    for (label, source, target) in [
        (
            "leftover source key",
            two_keys.as_slice(),
            inequality(&line(1, 0)),
        ),
        (
            "leftover target key",
            &[entry(&[0], 2)],
            target_with_two_keys,
        ),
        ("different keys", &[entry(&[7], 2)], inequality(&line(1, 0))),
        (
            "nonlinear target",
            &[entry(&[0], 2)],
            inequality(&[entry(&[0, 0], BigInt::from(1) << 64_usize)]),
        ),
    ] {
        compare(label, source, false, target, 2, Some(WRONG_GOAL));
    }
    compare(
        "nonlinear premise",
        &[entry(&[0], 2), entry(&[7, 7], BigInt::from(1) << 63_usize)],
        true,
        inequality(&line(1, 0)),
        2,
        Some(NONLINEAR),
    );
}

#[test]
fn all_256_atoms_and_a_separate_constant() {
    let mut source = vec![entry(&[], -1)];
    let mut target = vec![entry(&[], -1)];
    for id in (0..256).rev() {
        let sign = if id % 2 == 0 { -1 } else { 1 };
        source.push(entry(&[id], 3 * sign));
        target.push(entry(&[id], sign));
    }
    compare(
        "full atom table",
        &source,
        false,
        inequality(&target),
        3,
        None,
    );
    assert_eq!(target.pop().unwrap().0, [0]);
    compare(
        "full atom table with an omitted key",
        &source,
        false,
        inequality(&target),
        3,
        Some(WRONG_GOAL),
    );
}

#[test]
fn coefficients_and_divisors_cross_limb_and_bit_limits() {
    for bits in [31, 32, 63, 64, 2047_usize] {
        let unit = BigInt::from(1) << bits;
        let divisor: BigInt = &unit + 1;
        let multiple: BigInt = &unit * &divisor;
        for sign in [-1, 1] {
            let source = line(sign * &multiple, sign * (&multiple + 1));
            let target = inequality(&line(sign * &unit, sign * &unit - i64::from(sign < 0)));
            compare(
                &format!("{bits}-bit signed input ({sign})"),
                &source,
                false,
                target,
                divisor.clone(),
                None,
            );
        }
    }
    let max_coefficient: BigInt = (BigInt::from(1) << 4096_usize) - 1;
    let quotient = -(BigInt::from(1) << 3968_usize);
    compare(
        "max coefficient",
        &[entry(&[], -max_coefficient)],
        false,
        inequality(&[entry(&[], quotient)]),
        BigInt::from(1) << 128_usize,
        None,
    );
    compare(
        "max-width divisor, small negative dividend",
        &[entry(&[], -1)],
        false,
        inequality(&[entry(&[], -1)]),
        (BigInt::from(1) << 4095_usize) + BigInt::from(1),
        None,
    );
}
