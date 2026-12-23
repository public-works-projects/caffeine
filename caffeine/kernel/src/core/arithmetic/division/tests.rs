use super::*;
use crate::core::arithmetic::Failure;

mod guarded;
mod signed;
mod zero;

fn apply(conclusion: &Term, law: DivisionLaw, n: &Term, d: &Term) -> Result<()> {
    let mut work = Budget::new();
    let mut normal = Normalizer::new(&mut work);
    let goal = normal.goal(conclusion)?;
    check(&mut normal, &goal, Convention::Euclid, &law, n, d, None)
}

fn modulo(n: &Term, d: &Term) -> Term {
    binary(INT, "$int.mod", n.clone(), d.clone())
}

fn division(n: &Term, d: &Term) -> Term {
    binary(INT, "$int.div", n.clone(), d.clone())
}

#[test]
fn selects_exact_ground_laws_with_equality_and_order_orientation() {
    let n = Term::new(INT, Kind::Local("n".into()));
    let d = literal("-5");
    let r = modulo(&n, &d);
    let q = division(&n, &d);
    let product = binary(INT, "$int.mul", d.clone(), q);
    let sum = binary(INT, "$int.add", r.clone(), product);
    let rearranged = Term::eq(
        binary(INT, "$int.add", literal("1"), sum),
        binary(INT, "$int.add", n.clone(), literal("1")),
    );
    apply(&rearranged, DivisionLaw::Identity, &n, &d).unwrap();
    let lower = binary(BOOL, "$int.ge", r.clone(), literal("0"));
    apply(&lower, DivisionLaw::Lower, &n, &d).unwrap();
    let upper = binary(BOOL, "$int.le", r, literal("4"));
    apply(&upper, DivisionLaw::Upper, &n, &d).unwrap();
}

#[test]
fn refuses_different_terms_weakened_bounds_and_changed_row_kind() {
    let n = Term::new(INT, Kind::Local("n".into()));
    let m = Term::new(INT, Kind::Local("m".into()));
    let d = literal("-5");
    let r = modulo(&n, &d);
    let controls = [
        (
            binary(BOOL, "$int.le", r.clone(), literal("5")),
            DivisionLaw::Upper,
        ),
        (
            binary(BOOL, "$int.lt", r.clone(), d.clone()),
            DivisionLaw::Upper,
        ),
        (
            binary(BOOL, "$int.lt", literal("-2"), r.clone()),
            DivisionLaw::Lower,
        ),
        (Term::eq(r, literal("0")), DivisionLaw::Lower),
        (
            binary(BOOL, "$int.le", literal("0"), modulo(&m, &d)),
            DivisionLaw::Lower,
        ),
        (Term::new(BOOL, Kind::False), DivisionLaw::Identity),
    ];
    for (wrong, law) in controls {
        assert!(matches!(
            apply(&wrong, law, &n, &d),
            Err(Failure::Invalid(_))
        ));
    }
}

#[test]
fn requires_a_canonical_nonzero_literal_and_a_ground_integer() {
    let n = Term::new(INT, Kind::Local("n".into()));
    let d = literal("5");
    let lower = binary(BOOL, "$int.le", literal("0"), modulo(&n, &d));
    let bad_divisors = [
        literal("0"),
        literal("-0"),
        literal("05"),
        literal("-05"),
        literal("+5"),
        Term::new(INT, Kind::Local("d".into())),
        binary(INT, "$int.add", literal("2"), literal("3")),
    ];
    for d in bad_divisors {
        assert!(matches!(
            apply(&lower, DivisionLaw::Lower, &n, &d),
            Err(Failure::Invalid(_))
        ));
    }

    let quantifier = Term::new(BOOL, Kind::Forall(INT.into(), Term::new(BOOL, Kind::False)));
    let bad_dividends = [
        Term::new(BOOL, Kind::Local("p".into())),
        Term::new(INT, Kind::Bound(0)),
        Term::new(INT, Kind::App("f".into(), vec![quantifier])),
    ];
    for n in bad_dividends {
        assert!(matches!(
            apply(&lower, DivisionLaw::Lower, &n, &d),
            Err(Failure::Invalid(_))
        ));
    }
    let quotient = Term::eq(division(&n, &d), literal("0"));
    assert!(matches!(
        apply(
            &quotient,
            DivisionLaw::Quotient("0".into(), "0".into()),
            &n,
            &d
        ),
        Err(Failure::Invalid(_))
    ));
}

#[test]
fn evaluates_the_two_witnesses_for_all_divisor_signs_and_word_boundaries() {
    for (n, d, q, r) in [
        ("17", "5", "3", "2"),
        ("17", "-5", "-3", "2"),
        ("-17", "5", "-4", "3"),
        ("-17", "-5", "4", "3"),
        ("-3", "5", "-1", "2"),
        ("3", "-5", "0", "3"),
        ("0", "-5", "0", "0"),
        ("-17", "-1", "17", "0"),
        ("-17", "1", "-17", "0"),
        ("-4294967297", "-4294967296", "2", "4294967295"),
        ("18446744073709551616", "-4294967296", "-4294967296", "0"),
    ] {
        assert_pair(n, d, q, r);
    }
}

fn assert_pair(n: &str, d: &str, q: &str, r: &str) {
    let n = literal(n);
    let d = literal(d);
    let quotient = Term::eq(literal(q), division(&n, &d));
    let remainder = Term::eq(modulo(&n, &d), literal(r));
    apply(&quotient, DivisionLaw::Quotient(q.into(), r.into()), &n, &d).unwrap();
    apply(
        &remainder,
        DivisionLaw::Remainder(q.into(), r.into()),
        &n,
        &d,
    )
    .unwrap();
}

#[test]
fn refuses_an_incorrect_unselected_value_or_noncanonical_witness() {
    let n = literal("-17");
    let d = literal("-5");
    let q = Term::eq(division(&n, &d), literal("4"));
    let r = Term::eq(modulo(&n, &d), literal("3"));
    for (row, law) in [
        (&q, DivisionLaw::Quotient("4".into(), "2".into())),
        (&q, DivisionLaw::Quotient("3".into(), "-2".into())),
        (&q, DivisionLaw::Quotient("4".into(), "5".into())),
        (&q, DivisionLaw::Quotient("04".into(), "3".into())),
        (&r, DivisionLaw::Remainder("-4".into(), "3".into())),
        (&r, DivisionLaw::Remainder("3".into(), "4".into())),
        (&r, DivisionLaw::Quotient("4".into(), "3".into())),
        (&q, DivisionLaw::Remainder("4".into(), "3".into())),
    ] {
        assert!(matches!(apply(row, law, &n, &d), Err(Failure::Invalid(_))));
    }
}

#[test]
fn accepts_4096_bit_operands_without_forming_a_4097_bit_product() {
    let maximum = (BigInt::from(1) << 4096_usize) - 1_u32;
    let n = (-&maximum).to_string();
    let divisor = (&maximum - 1_u32).to_string();
    let remainder = (&maximum - 2_u32).to_string();
    assert_pair(&n, &divisor, "-2", &remainder);
    assert_pair(&n, &format!("-{divisor}"), "2", &remainder);

    let over_limit = literal(&(&maximum + 1_u32).to_string());
    let d = literal("-5");
    let row = Term::eq(division(&over_limit, &d), literal("0"));
    assert!(matches!(
        apply(
            &row,
            DivisionLaw::Quotient("0".into(), "0".into()),
            &over_limit,
            &d
        ),
        Err(Failure::Limit)
    ));
}

#[test]
fn opaque_dividend_is_ground_without_evaluating_its_semantic_value() {
    let maximum = (BigInt::from(1) << 4096_usize) - 1_u32;
    let factor = literal(&maximum.to_string());
    let n = binary(INT, "$int.mul", factor.clone(), factor);
    let d = literal("-5");
    let lower = binary(BOOL, "$int.le", literal("0"), modulo(&n, &d));
    apply(&lower, DivisionLaw::Lower, &n, &d).unwrap();
}

#[test]
fn debits_the_limb_schedule_before_accepting_a_pair() {
    let n = BigInt::from(-17);
    let d = BigInt::from(-5);
    // One cross word, eight input/buffer words, six output-validation words.
    for (convention, q, r) in [
        (Convention::Euclid, 4, 3),
        (Convention::Trunc, 3, -2),
        (Convention::Floor, 3, -2),
    ] {
        let q = BigInt::from(q);
        let r = BigInt::from(r);
        for limit in [0, 8, 9, 14] {
            let mut work = Budget::limited(limit);
            assert!(matches!(
                values::validate_pair(convention, &n, &d, &q, &r, &mut work),
                Err(Failure::Limit)
            ));
            assert_eq!(work.remaining(), 0);
        }
        let mut work = Budget::limited(15);
        values::validate_pair(convention, &n, &d, &q, &r, &mut work).unwrap();
        assert_eq!(work.remaining(), 0);
        for (limit, invalid) in [(14, false), (15, true)] {
            let mut work = Budget::limited(limit);
            let result = values::validate_pair(convention, &n, &d, &q, &BigInt::from(0), &mut work);
            assert_eq!(matches!(result, Err(Failure::Invalid(_))), invalid);
            assert_eq!(work.remaining(), 0);
        }
    }
}

#[test]
fn cumulative_budget_pays_for_the_pair_and_preserves_a_following_normalization() {
    let n = literal("-17");
    let d = literal("-5");
    let target = Term::eq(division(&n, &d), literal("4"));
    let law = DivisionLaw::Quotient("4".into(), "3".into());
    let mut work = Budget::limited(2048);
    let mut normal = Normalizer::new(&mut work);
    let goal = normal.goal(&target).unwrap();
    check(&mut normal, &goal, Convention::Euclid, &law, &n, &d, None).unwrap();
    let cost = 2048 - work.remaining();

    let mut work = Budget::limited(cost - 1);
    let mut normal = Normalizer::new(&mut work);
    let goal = normal.goal(&target).unwrap();
    assert!(matches!(
        check(&mut normal, &goal, Convention::Euclid, &law, &n, &d, None),
        Err(Failure::Limit)
    ));
    assert_eq!(work.remaining(), 0);

    let mut work = Budget::limited(cost + 100);
    let mut normal = Normalizer::new(&mut work);
    let goal = normal.goal(&target).unwrap();
    check(&mut normal, &goal, Convention::Euclid, &law, &n, &d, None).unwrap();
    assert_eq!(normal.work.remaining(), 100);
    let ordinary = normal.goal(&Term::eq(literal("2"), literal("2"))).unwrap();
    ordinary.check(&Row::zero(), normal.work).unwrap();
}
