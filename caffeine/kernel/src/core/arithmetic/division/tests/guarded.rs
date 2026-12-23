use super::*;

fn local(name: &str) -> Term {
    Term::new(INT, Kind::Local(name.into()))
}

fn lower(n: &Term, d: &Term) -> Term {
    binary(BOOL, "$int.le", literal("0"), modulo(n, d))
}

fn positive(d: &Term) -> Term {
    binary(BOOL, "$int.lt", literal("0"), d.clone())
}

fn guarded(conclusion: &Term, law: DivisionLaw, n: &Term, d: &Term, premise: &Term) -> Result<()> {
    let mut work = Budget::new();
    let mut normal = Normalizer::new(&mut work);
    let goal = normal.goal(conclusion)?;
    check(
        &mut normal,
        &goal,
        Convention::Euclid,
        &law,
        n,
        d,
        Some(premise),
    )
}

#[test]
fn accepts_exact_nonzero_both_ways_for_identity_and_lower() {
    let n = local("n");
    let d = binary(INT, "$int.add", local("d"), literal("2"));
    let product = binary(INT, "$int.mul", d.clone(), division(&n, &d));
    let identity = Term::eq(binary(INT, "$int.add", modulo(&n, &d), product), n.clone());
    for premise in [
        Term::negate(Term::eq(d.clone(), literal("0"))),
        Term::negate(Term::eq(literal("0"), d.clone())),
        positive(&d),
        binary(BOOL, "$int.lt", d.clone(), literal("0")),
    ] {
        guarded(&identity, DivisionLaw::Identity, &n, &d, &premise).unwrap();
        guarded(&lower(&n, &d), DivisionLaw::Lower, &n, &d, &premise).unwrap();
    }
}

#[test]
fn upper_bound_has_the_guarded_sign_in_both_order_orientations() {
    let n = literal("-17");
    let d = local("d");
    for (magnitude, guards) in [
        (
            d.clone(),
            [
                positive(&d),
                binary(BOOL, "$int.gt", d.clone(), literal("0")),
            ],
        ),
        (
            binary(INT, "$int.mul", d.clone(), literal("-1")),
            [
                binary(BOOL, "$int.lt", d.clone(), literal("0")),
                binary(BOOL, "$int.gt", literal("0"), d.clone()),
            ],
        ),
    ] {
        let upper = binary(BOOL, "$int.gt", magnitude, modulo(&n, &d));
        for premise in &guards {
            guarded(&upper, DivisionLaw::Upper, &n, &d, premise).unwrap();
        }
        let no_sign = Term::negate(Term::eq(d.clone(), literal("0")));
        assert!(matches!(
            guarded(&upper, DivisionLaw::Upper, &n, &d, &no_sign),
            Err(Failure::Invalid(_))
        ));
    }
    let wrong = binary(BOOL, "$int.lt", modulo(&n, &d), d.clone());
    let negative = binary(BOOL, "$int.lt", d.clone(), literal("0"));
    assert!(matches!(
        guarded(&wrong, DivisionLaw::Upper, &n, &d, &negative),
        Err(Failure::Invalid(_))
    ));
}

#[test]
fn refuses_non_exact_guards_and_wrong_ranks() {
    let n = local("n");
    let d = local("d");
    let is_positive = positive(&d);
    let bottom = Term::new(BOOL, Kind::False);
    let conjunct = Term::negate(Term::imp(
        is_positive.clone(),
        Term::negate(is_positive.clone()),
    ));
    let lower = lower(&n, &d);
    for wrong in [
        positive(&local("e")),
        positive(&binary(INT, "$int.add", d.clone(), literal("0"))),
        binary(BOOL, "$int.lt", literal("1"), d.clone()),
        binary(BOOL, "$int.lt", literal("-0"), d.clone()),
        binary(BOOL, "$int.le", literal("0"), d.clone()),
        Term::negate(binary(BOOL, "$int.le", d.clone(), literal("0"))),
        conjunct,
        Term::imp(is_positive, bottom.clone()),
        binary(INT, "$int.lt", literal("0"), d.clone()),
        binary(BOOL, "$int.lt", literal("0"), bottom),
        Term::new(BOOL, Kind::App("$int.lt".into(), vec![d.clone()])),
    ] {
        assert!(matches!(
            guarded(&lower, DivisionLaw::Lower, &n, &d, &wrong),
            Err(Failure::Invalid(_))
        ));
    }
}

#[test]
fn refuses_explicit_zero_free_bound_indices_and_guarded_value_laws() {
    let n = literal("-17");
    let bound = Term::new(INT, Kind::Bound(0));
    let mut work = Budget::new();
    for bad in [literal("0"), bound.clone()] {
        assert!(matches!(
            guard::check(&positive(&bad), &bad, &mut work),
            Err(Failure::Invalid(_))
        ));
    }
    let d = literal("5");
    let mut normal = Normalizer::new(&mut work);
    let error = check(
        &mut normal,
        &Goal::False,
        Convention::Euclid,
        &DivisionLaw::Lower,
        &bound,
        &d,
        Some(&positive(&d)),
    );
    assert!(matches!(error, Err(Failure::Invalid(message)) if message.contains("ground term")));
    let q = Term::eq(division(&n, &d), literal("-4"));
    let r = Term::eq(modulo(&n, &d), literal("3"));
    for (row, law) in [
        (&q, DivisionLaw::Quotient("-4".into(), "3".into())),
        (&r, DivisionLaw::Remainder("-4".into(), "3".into())),
    ] {
        assert!(matches!(
            guarded(row, law, &n, &d, &positive(&d)),
            Err(Failure::Invalid(_))
        ));
    }
}

#[test]
fn debits_guard_and_divisor_visits_then_prepays_exact_term_comparison() {
    let d = binary(INT, "$int.add", local("d"), literal("2"));
    let premise = positive(&d);
    // Three nodes of measured size 3 in d, plus two such nodes in its guard.
    let visits = 3 * 4 + 5 * 4;
    let comparison = 3 * 3 + 5 * 3;
    for limit in [0, visits - 1, visits, visits + comparison - 1] {
        let mut work = Budget::limited(limit);
        assert!(matches!(
            guard::check(&premise, &d, &mut work),
            Err(Failure::Limit)
        ));
        assert_eq!(work.remaining(), 0);
    }
    let mut work = Budget::limited(visits + comparison);
    assert!(matches!(
        guard::check(&premise, &d, &mut work),
        Ok(guard::Sign::Positive)
    ));
    assert_eq!(work.remaining(), 0);
}

#[test]
fn guard_term_cap_counts_repeated_occurrences_of_shared_subterms() {
    let mut d = local("d");
    for _ in 0..12 {
        d = binary(INT, "f", d.clone(), d);
    }
    let mut work = Budget::new();
    assert!(matches!(
        guard::check(&positive(&d), &d, &mut work),
        Err(Failure::Limit)
    ));
}
