use super::{add, comparison, falsehood, int, local, mul};
use crate::core::arithmetic::{Failure, Lookup};
use crate::core::{Kind, Term};
use crate::syntax::Param;

fn and(a: Term, b: Term) -> Term {
    Term::negate(Term::disj(Term::negate(a), Term::negate(b)))
}

fn matches(earlier: &[Term], decrease: &Term) -> bool {
    Lookup::default()
        .first_match(earlier.iter(), decrease)
        .unwrap()
        .is_some()
}

#[test]
fn the_first_matching_occurrence_stops_the_comparison() {
    let goal = comparison("lt", local("x", "Int"), int("0"));
    let other = comparison("le", local("x", "Int"), int("0"));
    let reversed = comparison("gt", int("0"), local("x", "Int"));
    let mut over_limit = other.clone();
    for _ in 0..130 {
        over_limit = Term::disj(over_limit, other.clone());
    }
    let earlier = [other, reversed, goal.clone(), over_limit];
    assert!(matches!(
        Lookup::default().first_match(earlier.iter(), &goal),
        Ok(Some(1))
    ));
}

#[test]
fn operand_normalization_preserves_strictness_and_the_comparison_boundary() {
    let x = local("x", "Int");
    let y = local("y", "Int");
    let p = mul(x.clone(), add(x.clone(), int("1")));
    let expanded = add(mul(x.clone(), x.clone()), x);
    let q = add(y.clone(), int("2"));
    let goal = comparison("lt", p.clone(), q.clone());
    let reversed = comparison("gt", add(int("2"), y), expanded);
    assert!(matches(&[reversed], &goal));
    assert!(matches(
        &[comparison("ge", q.clone(), p.clone())],
        &comparison("le", p.clone(), q.clone())
    ));
    for near_match in [
        comparison("le", p.clone(), q.clone()),
        comparison("le", add(p.clone(), int("1")), q.clone()),
        comparison("lt", add(p.clone(), int("1")), add(q.clone(), int("1"))),
        comparison("lt", add(p, int("1")), q),
    ] {
        assert!(!matches(&[near_match], &goal));
    }
}

#[test]
fn boolean_keys_preserve_connective_boundaries_and_multiplicity() {
    let a = comparison("lt", local("a", "Int"), int("0"));
    let b = comparison("le", local("b", "Int"), int("0"));
    let c = comparison("lt", local("c", "Int"), int("0"));
    let disjunction = Term::disj(a.clone(), Term::disj(b.clone(), a.clone()));
    let reordered = Term::disj(Term::disj(a.clone(), a.clone()), b.clone());
    let goal = and(disjunction.clone(), and(b.clone(), c.clone()));
    assert!(matches(&[and(and(c.clone(), reordered), b.clone())], &goal));
    for separate in [
        vec![disjunction.clone(), b.clone(), c.clone()],
        vec![and(
            Term::disj(a.clone(), b.clone()),
            and(b.clone(), c.clone()),
        )],
        vec![Term::disj(disjunction, and(b.clone(), c.clone()))],
    ] {
        assert!(!matches(&separate, &goal));
    }
    let combined = and(c.clone(), Term::disj(a.clone(), b.clone()));
    let distributed = Term::disj(and(c.clone(), a), and(c, b));
    assert!(!matches(&[distributed], &combined));
}

#[test]
fn opaque_atoms_share_ids_with_the_target_and_are_compared_as_typed_terms() {
    let f = |arg| Term::new("Int", Kind::App("f".into(), vec![arg]));
    let target = comparison("lt", f(local("x", "A")), int("0"));
    let unrelated = comparison("lt", f(local("x", "B")), int("0"));
    assert!(!matches(&[unrelated], &target));

    // More disjoint candidates than the per-comparison atom table permits.
    let mut earlier: Vec<_> = (0..300)
        .map(|i| comparison("lt", f(local(&format!("x{i}"), "A")), int("0")))
        .collect();
    assert!(!matches(&earlier, &target));
    earlier.push(comparison("gt", int("0"), f(local("x", "A"))));
    assert!(matches(&earlier, &target));
}

#[test]
fn unsupported_occurrences_are_skipped_without_recognizing_substatements() {
    let x = local("x", "Int");
    let goal = comparison("lt", x.clone(), int("0"));
    let reflexivity = Term::eq(x.clone(), x.clone());
    let implication = Term::imp(reflexivity.clone(), goal.clone());
    assert!(!matches(std::slice::from_ref(&implication), &goal));
    assert!(!matches(std::slice::from_ref(&reflexivity), &reflexivity));
    let negated = Term::negate(goal.clone());
    assert!(!matches(std::slice::from_ref(&negated), &negated));

    let mut large = x.clone();
    for _ in 0..6 {
        large = mul(large.clone(), large);
    }
    let large = comparison("lt", large, x);
    let unsupported = Term::disj(large, reflexivity);
    let quantified = Term::forall(
        &Param {
            name: "x".into(),
            sort: "Int".into(),
        },
        goal.clone(),
    );
    let opaque = Term::new("Int", Kind::App("f".into(), vec![quantified]));
    let unsupported_atom = comparison("lt", opaque, int("0"));
    assert!(matches(
        &[
            implication,
            unsupported,
            unsupported_atom,
            falsehood(),
            goal.clone()
        ],
        &goal
    ));
}

#[test]
fn constant_truth_requires_an_identical_checked_statement() {
    let goal = comparison("lt", int("1"), int("2"));
    assert!(!matches(&[], &goal));
    assert!(!matches(&[comparison("lt", int("2"), int("3"))], &goal));
    assert!(matches(&[comparison("gt", int("2"), int("1"))], &goal));
    let truth = Term::negate(falsehood());
    assert!(!matches(std::slice::from_ref(&truth), &truth));
}

#[test]
fn formula_and_key_bounds_fail_closed() {
    let goal = comparison("lt", int("0"), int("1"));
    let mut large = goal.clone();
    for _ in 0..9 {
        large = and(large.clone(), large);
    }
    let mut deep = goal.clone();
    for _ in 0..130 {
        deep = Term::disj(deep, goal.clone());
    }
    let huge_coefficient = int(&"9".repeat(1100));
    let mut large_key = comparison("lt", huge_coefficient.clone(), huge_coefficient);
    for _ in 0..7 {
        large_key = and(large_key.clone(), large_key);
    }
    for over_limit in [large, deep, large_key] {
        assert!(matches!(
            Lookup::default().first_match(std::iter::once(&goal), &over_limit),
            Err(Failure::Limit)
        ));
    }
}

#[test]
fn the_lookup_work_budget_is_cumulative_across_calls() {
    let target = comparison("le", local("x", "Int"), int("0"));
    let other = comparison("lt", local("y", "Int"), int("0"));
    let earlier = vec![other; 128];
    let proof = [target.clone()];
    let mut lookup = Lookup::default();
    for _ in 0..1_000 {
        match lookup.first_match(earlier.iter(), &target) {
            Ok(None) => (),
            Err(Failure::Limit) => {
                assert!(matches!(
                    lookup.first_match(proof.iter(), &target),
                    Err(Failure::Limit)
                ));
                assert!(matches!(
                    lookup.clone().first_match(proof.iter(), &target),
                    Err(Failure::Limit)
                ));
                assert!(matches(&proof, &target));
                return;
            }
            other => panic!("unexpected lookup: {other:?}"),
        }
    }
    panic!("lookup never exhausted its cumulative work budget");
}
