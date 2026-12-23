use super::*;
use num_bigint::BigInt;

fn application(sort: &str, name: &str, operands: Vec<Term>) -> Term {
    Term::new(sort, Kind::App(name.into(), operands))
}

fn local(sort: &str, name: &str) -> Term {
    Term::new(sort, Kind::Local(name.into()))
}

fn embed(term: &Term) -> Term {
    application(REAL, EMBED, vec![term.clone()])
}

fn literal(spelling: &str) -> Term {
    application(REAL, &format!("$real.{spelling}"), vec![])
}

fn add(left: Term, right: Term) -> Term {
    application(REAL, "$real.add", vec![left, right])
}

fn multiply(left: Term, right: Term) -> Term {
    application(REAL, "$real.mul", vec![left, right])
}

fn bound(op: &str, left: Term, right: Term) -> Term {
    application(BOOL, &format!("$real.{op}"), vec![left, right])
}

fn replay(target: &Term, n: &Term, k: &str, left: Arm<'_>, right: Arm<'_>) -> Result<()> {
    check(
        &mut Normalizer::new(&mut Budget::new()),
        target,
        n,
        k,
        left,
        right,
    )
}

fn units(op: &str) -> (Term, Term, Term, Term) {
    let n = local(INT, "n");
    let x = local(REAL, "x");
    let needed = bound(op, add(embed(&n), x.clone()), literal("1/2"));
    let adjust = bound(op, x.clone(), literal("0/1"));
    let conclusion = bound(
        op,
        add(embed(&n), multiply(literal("2/1"), x)),
        literal("1/1"),
    );
    (n, needed, adjust, conclusion)
}

#[test]
fn replays_the_same_real_bound_from_each_local_guard() {
    let (n, needed, adjust, goal) = units("ge");
    replay(
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("1", None)],
        vec![("1", None), ("2", Some(&adjust))],
    )
    .unwrap();
    let error = replay(
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("1", None)],
        vec![("2", Some(&adjust))],
    );
    assert!(matches!(error, Err(Failure::Invalid(message)) if message.contains("right split arm")));
    let error = replay(
        &goal,
        &n,
        "0",
        vec![("1", None), ("2", Some(&adjust))],
        vec![("2", Some(&needed)), ("1", None)],
    );
    assert!(matches!(error, Err(Failure::Invalid(message)) if message.contains("left split arm")));
}

#[test]
fn respects_the_signed_threshold_and_successor() {
    let n = local(INT, "n");
    let x = local(REAL, "x");
    let needed = bound("ge", add(embed(&n), x.clone()), literal("-13/10"));
    let adjust = bound("ge", x.clone(), literal("0/1"));
    let goal = bound(
        "ge",
        add(multiply(literal("7/10"), embed(&n)), x),
        literal("-7/10"),
    );
    replay(
        &goal,
        &n,
        "-2",
        vec![("1", Some(&needed)), ("3/10", None)],
        vec![("7/10", None), ("1", Some(&adjust))],
    )
    .unwrap();
    let error = replay(
        &goal,
        &n,
        "-1",
        vec![("1", Some(&needed)), ("3/10", None)],
        vec![("7/10", None), ("1", Some(&adjust))],
    );
    assert!(matches!(error, Err(Failure::Invalid(_))));
}

#[test]
fn both_arms_need_strictness_for_the_exact_strict_target() {
    let (n, needed, adjust, goal) = units("gt");
    replay(
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("1", None)],
        vec![("1", None), ("2", Some(&adjust))],
    )
    .unwrap();
    let (_, _, weak, _) = units("ge");
    let error = replay(
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("1", None)],
        vec![("1", None), ("2", Some(&weak)), ("0", Some(&adjust))],
    );
    assert!(matches!(error, Err(Failure::Invalid(message)) if message.contains("right split arm")));
}

#[test]
fn both_arms_can_refute_the_same_gap_between_integers() {
    let n = local(INT, "n");
    let above = bound("gt", embed(&n), literal("0/1"));
    let below = bound("lt", embed(&n), literal("1/1"));
    let goal = Term::new(BOOL, Kind::False);
    replay(
        &goal,
        &n,
        "0",
        vec![("1", None), ("1", Some(&above))],
        vec![("1", None), ("1", Some(&below))],
    )
    .unwrap();
    let error = replay(
        &goal,
        &n,
        "0",
        vec![("1", None), ("1", Some(&above))],
        vec![("1", None)],
    );
    assert!(matches!(error, Err(Failure::Invalid(message)) if message.contains("right split arm")));
}

#[test]
fn checks_the_domain_affinity_and_weight_of_every_input_even_at_weight_zero() {
    let (n, needed, adjust, goal) = units("ge");
    let x = local(REAL, "x");
    let product = multiply(x.clone(), x);
    let nonlinear = bound("ge", product.clone(), literal("0/1"));
    let int_row = application(
        BOOL,
        "$int.ge",
        vec![n.clone(), application(INT, "$int.0", vec![])],
    );
    for bad in [&nonlinear, &int_row] {
        let error = replay(
            &goal,
            &n,
            "0",
            vec![("2", Some(&needed)), ("1", None), ("0", Some(bad))],
            vec![("1", None), ("2", Some(&adjust))],
        );
        assert!(
            matches!(error, Err(Failure::Invalid(message)) if message.contains("left split arm"))
        );
    }
    let error = replay(
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("-1", None)],
        vec![("1", None), ("2", Some(&adjust))],
    );
    assert!(
        matches!(error, Err(Failure::Invalid(message)) if message.contains("nonnegative weight"))
    );
    let cancelled = bound("ge", product.clone(), product);
    replay(
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("1", None), ("0", Some(&cancelled))],
        vec![("1", None), ("2", Some(&adjust))],
    )
    .unwrap();
}

#[test]
fn rejects_nonlocal_split_operands_wrong_targets_and_noninteger_thresholds() {
    let (n, _, _, goal) = units("ge");
    for operand in [
        local(REAL, "n"),
        application(INT, "$int.0", vec![]),
        Term::new(INT, Kind::Bound(0)),
    ] {
        let error = replay(&goal, &operand, "0", vec![], vec![]);
        assert!(
            matches!(error, Err(Failure::Invalid(message)) if message.contains("Int local variable"))
        );
    }
    let x = local(REAL, "x");
    let product = multiply(x.clone(), x.clone());
    for target in [
        Term::eq(x, literal("0/1")),
        bound("ge", product, literal("0/1")),
    ] {
        assert!(matches!(
            replay(&target, &n, "0", vec![], vec![]),
            Err(Failure::Invalid(_))
        ));
    }
    for k in ["1/2", "1.0", "+1", ""] {
        assert!(matches!(
            replay(&goal, &n, k, vec![], vec![]),
            Err(Failure::Invalid(_))
        ));
    }
}

#[test]
fn charges_both_arms_on_the_same_budget_and_restores_atom_state() {
    let (n, needed, adjust, goal) = units("ge");
    let mut work = Budget::new();
    let start = work.remaining();
    let mut normal = Normalizer::new(&mut work);
    let previous_atom = local(REAL, "prior");
    normal.atom_id(&previous_atom, 0).unwrap();
    let before = normal.work.remaining();
    check(
        &mut normal,
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("1", None)],
        vec![("1", None), ("2", Some(&adjust))],
    )
    .unwrap();
    let full_cost = before - normal.work.remaining();
    assert_eq!(normal.atom_count(), 1);
    assert_eq!(normal.atom_id(&previous_atom, 0).unwrap(), 0);
    let mut work = Budget::limited(start - before + full_cost - 1);
    let mut normal = Normalizer::new(&mut work);
    normal.atom_id(&previous_atom, 0).unwrap();
    let error = check(
        &mut normal,
        &goal,
        &n,
        "0",
        vec![("2", Some(&needed)), ("1", None)],
        vec![("1", None), ("2", Some(&adjust))],
    );
    assert!(matches!(error, Err(Failure::Limit)));
    assert_eq!(normal.work.remaining(), 0);
    assert_eq!(normal.atom_count(), 1);
}

#[test]
fn bounds_premises_and_the_integer_successor_before_replay() {
    let (n, _, _, goal) = units("ge");
    let over_cap = vec![("1", None); MAX_INPUTS + 1];
    assert!(matches!(
        replay(&goal, &n, "0", over_cap.clone(), vec![]),
        Err(Failure::Limit)
    ));
    assert!(matches!(
        replay(&goal, &n, "0", vec![], over_cap),
        Err(Failure::Limit)
    ));
    let max = (BigInt::from(1_u8) << 4096_usize) - 1_u8;
    assert!(matches!(
        replay(&goal, &n, &max.to_string(), vec![], vec![]),
        Err(Failure::Limit)
    ));
}
