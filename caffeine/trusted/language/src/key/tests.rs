use super::{Formula, Key};
use crate::syntax::{Atom, Term};
use crate::types::Symbol;

fn atom(name: &'static str) -> Formula<'static> {
    Formula::Atomic(Atom::Predicate(Term {
        name: Symbol::sign(name),
        args: Some(Vec::new()),
        short: None,
    }))
}

fn not(formula: Formula<'static>) -> Formula<'static> {
    Formula::Not(Box::new(formula))
}

fn implies(left: Formula<'static>, right: Formula<'static>) -> Formula<'static> {
    Formula::Implies(Box::new(left), Box::new(right))
}

#[test]
fn clause_comparison_accepts_currying_contraposition_and_de_morgan() {
    let [p, q, r] = [atom("P"), atom("Q"), atom("R")];
    let clause = Key::of(&implies(p.clone(), implies(q.clone(), r.clone())));
    let grouped = implies(Formula::And(vec![q.clone(), p.clone()]), r);
    assert!(clause == Key::of(&grouped));

    let never = implies(p.clone(), implies(q.clone(), Formula::False));
    let denied = not(Formula::And(vec![p.clone(), q.clone()]));
    assert!(Key::of(&never) == Key::of(&denied));
    assert!(Key::of(&implies(p.clone(), q.clone())) == Key::of(&implies(not(q), not(p))));
    assert!(Key::of(&not(never)) == Key::of(&denied).negated());
}

#[test]
fn neutral_and_singleton_groups_disappear_before_maximal_collection() {
    let p = atom("P");
    let q = atom("Q");
    let falsity = Formula::False;
    let truth = not(falsity.clone());
    let nested = Formula::Or(vec![
        Formula::And(vec![truth.clone(), Formula::Or(vec![p.clone(), q.clone()])]),
        Formula::Or(vec![falsity.clone(), p.clone()]),
    ]);
    let flat = Formula::Or(vec![p.clone(), p.clone(), q.clone()]);
    assert!(Key::of(&nested) == Key::of(&flat));
    assert!(Key::of(&Formula::And(vec![p.clone(), truth])) == Key::of(&p));
    assert!(Key::of(&Formula::Or(vec![q.clone(), falsity])) == Key::of(&q));
    assert!(Key::of(&not(not(p.clone()))) == Key::of(&p));
    assert!(matches!(Key::of(&Formula::<Symbol>::False), Key::Or(parts) if parts.is_empty()));
    assert!(matches!(Key::of(&not(Formula::<Symbol>::False)), Key::And(parts) if parts.is_empty()));
}

#[test]
fn key_contracts_duplicates_without_absorption_or_distribution() {
    let [p, q, r] = [atom("P"), atom("Q"), atom("R")];
    assert!(Key::of(&Formula::Or(vec![p.clone(), p.clone()])) == Key::of(&p));
    assert!(Key::of(&Formula::And(vec![p.clone(), not(p.clone())])) != Key::of(&Formula::False));
    assert!(
        Key::of(&Formula::Or(vec![p.clone(), not(p.clone())])) != Key::of(&not(Formula::False))
    );
    assert!(Key::of(&Formula::And(vec![p.clone(), Formula::False])) != Key::of(&Formula::False));
    let nested = Formula::And(vec![p.clone(), Formula::Or(vec![q.clone(), r.clone()])]);
    let distributed = Formula::Or(vec![
        Formula::And(vec![p.clone(), q]),
        Formula::And(vec![p, r]),
    ]);
    assert!(Key::of(&nested) != Key::of(&distributed));
}

#[test]
fn signed_iff_keeps_operand_order_and_normalizes_without_expansion() {
    let p = atom("P");
    let q = atom("Q");
    let iff = |left, right| Formula::Iff(Box::new(left), Box::new(right));
    let key = Key::of(&iff(not(not(p.clone())), q.clone()));
    assert!(key == Key::of(&iff(p.clone(), q.clone())));
    assert!(key != Key::of(&iff(q.clone(), p.clone())));
    assert!(matches!(key.negated(), Key::Iff(false, _, _)));

    let chain = (0..64).fold(p, |inner, _| iff(inner, q.clone()));
    let chain = Key::of(&chain);
    let mut cursor = &chain;
    for _ in 0..64 {
        let Key::Iff(true, left, right) = cursor else {
            panic!("expected an unexpanded iff");
        };
        assert!(**right == Key::of(&q));
        cursor = left;
    }
    assert!(matches!(cursor, Key::Atom(true, _)));
}

#[test]
fn requirement_formulas_round_trip_the_key_and_its_complement() {
    let [p, q, r] = [atom("P"), atom("Q"), atom("R")];
    let iff = Formula::Iff(Box::new(p.clone()), Box::new(q.clone()));
    let formula = implies(Formula::Or(vec![iff, not(q)]), Formula::And(vec![p, r]));
    for formula in [formula, Formula::False, not(Formula::False)] {
        let key = Key::of(&formula);
        let complement = key.negated();
        assert!(Key::of(&key.formula()) == key);
        assert!(Key::of(&complement.formula()) == complement);
        assert!(Key::of(&not(formula)) == complement);
        assert!(complement.negated() == key);
    }
}

#[test]
fn contracting_an_opposite_group_exposes_its_surrounding_connective() {
    let [p, q, r] = [atom("P"), atom("Q"), atom("R")];
    let pair = Formula::Or(vec![q.clone(), p.clone()]);
    let inner = Formula::And(vec![pair.clone(), pair]);
    let nested = Formula::Or(vec![inner, p.clone(), r.clone()]);
    let flat = Formula::Or(vec![p, q, r]);
    assert!(Key::of(&nested) == Key::of(&flat));
    assert!(Key::of(&not(nested)) == Key::of(&flat).negated());
}

#[test]
fn the_judge_does_not_tell_these_spellings_apart() {
    let iff = |a, b| Formula::Iff(Box::new(a), Box::new(b));
    let (p, q, r) = (atom("P"), atom("Q"), atom("R"));
    let same = |left: &Formula<'static>, right: &Formula<'static>| {
        Key::of(left).same() == Key::of(right).same()
    };
    assert!(same(&iff(p.clone(), q.clone()), &iff(q.clone(), p.clone())));
    let turned = iff(not(q.clone()), p.clone());
    assert!(same(&iff(p.clone(), not(q.clone())), &turned));
    assert!(same(&not(iff(p.clone(), q.clone())), &turned));
    assert!(!same(&iff(p.clone(), q.clone()), &turned));
    assert!(same(&iff(p.clone(), not(Formula::False)), &p));
    assert!(same(&iff(Formula::False, p.clone()), &not(p.clone())));
    let both = Formula::And(vec![p.clone(), q.clone()]);
    assert!(same(&Formula::Or(vec![both.clone(), p.clone()]), &p));
    assert!(!same(&Formula::Or(vec![both, r.clone()]), &r));
}
