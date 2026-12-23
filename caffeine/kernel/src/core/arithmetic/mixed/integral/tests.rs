use super::super::super::Failure;
use super::*;
use normalize::{EMBED, INT, REAL};

fn app(sort: &str, name: &str, args: Vec<Term>) -> Term {
    Term::new(sort, Kind::App(name.into(), args))
}

fn local(sort: &str, name: &str) -> Term {
    Term::new(sort, Kind::Local(name.into()))
}

fn integral(x: Term) -> Term {
    app(BOOL, "$mixed.is_integer", vec![x])
}

fn embed(n: Term) -> Term {
    app(REAL, EMBED, vec![n])
}

fn embedded_floor(x: Term) -> Term {
    embed(app(INT, "$mixed.floor", vec![x]))
}

fn replay(goal: &Term, fact: Option<&Term>) -> Result<()> {
    check(&mut Budget::new(), goal, fact)
}

#[test]
fn the_fact_free_rule_checks_embeddings_and_signed_literal_residuals() {
    let cast = integral(embed(local(INT, "n")));
    replay(&cast, None).unwrap();
    assert!(replay(&Term::negate(cast), None).is_err());
    for (literal, integral_value) in [
        ("0/1", true),
        ("-2/1", true),
        ("9/1", true),
        ("-13/10", false),
        ("3/2", false),
    ] {
        let goal = integral(app(REAL, &format!("$real.{literal}"), vec![]));
        assert_eq!(replay(&goal, None).is_ok(), integral_value);
        assert_eq!(replay(&Term::negate(goal), None).is_ok(), !integral_value);
    }
    assert!(replay(&integral(local(REAL, "x")), None).is_err());
    assert!(replay(&integral(embed(local(REAL, "x"))), None).is_err());
    assert!(replay(&integral(local(INT, "x")), None).is_err());
}

#[test]
fn floor_equivalence_replays_in_both_directions_and_polarities() {
    let x = local(REAL, "x");
    let cast = embedded_floor(x.clone());
    let integral = integral(x.clone());
    for eq in [Term::eq(x.clone(), cast.clone()), Term::eq(cast, x)] {
        replay(&integral, Some(&eq)).unwrap();
        replay(&eq, Some(&integral)).unwrap();
        let nonintegral = Term::negate(integral.clone());
        let different = Term::negate(eq.clone());
        replay(&nonintegral, Some(&different)).unwrap();
        replay(&different, Some(&nonintegral)).unwrap();
        assert!(replay(&integral, Some(&different)).is_err());
        assert!(replay(&eq, Some(&nonintegral)).is_err());
    }
}

#[test]
fn ordinary_embedded_witnesses_support_positive_introduction_only() {
    let x = local(REAL, "x");
    let n = embed(local(INT, "n"));
    let goal = integral(x.clone());
    for eq in [Term::eq(x.clone(), n.clone()), Term::eq(n, x.clone())] {
        replay(&goal, Some(&eq)).unwrap();
        assert!(replay(&eq, Some(&goal)).is_err());
        let different = Term::negate(eq);
        assert!(replay(&Term::negate(goal.clone()), Some(&different)).is_err());
    }
    let bad = Term::eq(x.clone(), embedded_floor(local(REAL, "y")));
    assert!(replay(&bad, Some(&goal)).is_err());
    assert!(replay(&Term::negate(goal), Some(&Term::negate(bad.clone()))).is_err());
    assert!(replay(&integral(local(REAL, "z")), Some(&bad)).is_err());
}

#[test]
fn both_whole_inputs_are_measured_before_matching() {
    let x = local(REAL, "x");
    let goal = integral(x.clone());
    let eq = Term::eq(x.clone(), embedded_floor(x.clone()));
    let mut work = Budget::new();
    let start = work.remaining();
    check(&mut work, &goal, Some(&eq)).unwrap();
    let charge = start - work.remaining();
    assert!(matches!(
        check(&mut Budget::limited(charge - 1), &goal, Some(&eq)),
        Err(Failure::Limit)
    ));

    let wide = (0..12).fold(x.clone(), |term, _| {
        app(REAL, "binary", vec![term.clone(), term])
    });
    assert!(matches!(
        replay(&goal, Some(&Term::eq(x, wide))),
        Err(Failure::Limit)
    ));
    let bound = embed(Term::new(INT, Kind::Bound(0)));
    let unground = integral(bound);
    assert!(matches!(
        replay(&goal, Some(&unground)),
        Err(Failure::Invalid(message)) if message.contains("ground")
    ));
    assert!(matches!(
        replay(&unground, None),
        Err(Failure::Invalid(message)) if message.contains("ground")
    ));
}
