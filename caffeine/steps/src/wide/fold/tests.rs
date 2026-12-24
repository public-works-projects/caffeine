use super::*;
use crate::syntax::{Atom, Term};

type Form = Formula<'static>;

fn atom(name: &'static str) -> Form {
    Form::Atomic(Atom::Predicate(Term {
        name,
        args: Some(vec![]),
    }))
}

fn not(formula: Form) -> Form {
    Form::Not(Box::new(formula))
}

fn implies(left: Form, right: Form) -> Form {
    Form::Implies(Box::new(left), Box::new(right))
}

fn iff(left: Form, right: Form) -> Form {
    Form::Iff(Box::new(left), Box::new(right))
}

fn added(rows: &[Form], cited: Option<usize>) -> Vec<Entry> {
    let mut compiler = Compiler::default();
    let mut budget = Budget::default();
    let mut base = BTreeMap::new();
    let mut db = Vec::new();
    for (row, formula) in rows.iter().enumerate() {
        for clause in compiler.compile(formula, true, &mut budget).unwrap() {
            base.entry(clause.clone()).or_insert_with(|| {
                let index = db.len();
                db.push(Entry {
                    clause,
                    sources: vec![row],
                    marked: cited == Some(row),
                });
                index
            });
        }
    }
    let before = db.len();
    let atoms = compiler.atoms();
    let rows = rows.iter().collect::<Vec<_>>();
    extend(&rows, &base, &mut compiler, &mut db, &mut budget).unwrap();
    assert_eq!(atoms, compiler.atoms());
    db.split_off(before)
}

#[test]
fn divided_iff_gets_one_gate_and_keeps_all_actual_witnesses() {
    let (a, b, c) = (atom("A"), atom("B"), atom("C"));
    let rows = [
        implies(a.clone(), b.clone()),
        implies(b.clone(), a.clone()),
        implies(Formula::And(vec![a.clone(), b.clone()]), c.clone()),
        implies(Formula::And(vec![not(a), not(b)]), c),
    ];
    let folded = added(&rows, Some(1));
    assert_eq!(folded.len(), 6);
    let marked = folded
        .iter()
        .filter(|entry| entry.marked)
        .collect::<Vec<_>>();
    assert_eq!(marked.len(), 1);
    assert_eq!(marked[0].sources, [0, 1]);
    assert_eq!(marked[0].clause.len(), 1);
    assert!(
        folded
            .iter()
            .any(|entry| entry.sources == [2, 3] && !entry.marked)
    );
    assert_eq!(
        folded
            .iter()
            .filter(|entry| entry.sources.is_empty())
            .count(),
        4
    );
}

#[test]
fn a_named_compound_requires_both_complete_signs() {
    let (a, b, c) = (atom("A"), atom("B"), atom("C"));
    let rows = [
        implies(c, iff(a.clone(), b.clone())),
        Formula::Or(vec![a, b]),
    ];
    assert!(added(&rows, None).is_empty());
}

#[test]
fn grouped_pairs_get_a_gate_flat_pairs_do_not() {
    let (a, b, c, d, f) = (atom("A"), atom("B"), atom("C"), atom("D"), atom("F"));
    let left = Formula::Or(vec![a.clone(), b.clone()]);
    let right = Formula::Or(vec![c.clone(), d.clone()]);
    let grouped = [
        left.clone(),
        right.clone(),
        implies(Formula::And(vec![left.clone(), right.clone()]), f.clone()),
    ];
    let mut flat = vec![left, right];
    for x in [a, b] {
        for y in [&c, &d] {
            flat.push(implies(Formula::And(vec![x.clone(), y.clone()]), f.clone()));
        }
    }
    assert!(
        added(&grouped, Some(0))
            .iter()
            .any(|entry| entry.marked && entry.sources == [0, 1])
    );
    assert!(added(&flat, Some(0)).is_empty());
}

#[test]
fn a_written_overlapping_guard_skips_only_its_tautological_unions() {
    let (a, b, c) = (atom("A"), atom("B"), atom("C"));
    let agreement = iff(Formula::Or(vec![a.clone(), b]), c);
    let rows = [implies(not(a), agreement.clone()), not(agreement)];
    let folded = added(&rows, Some(1));
    assert_eq!(folded.len(), 8);
    assert!(
        folded
            .iter()
            .any(|entry| entry.sources == [0] && entry.clause.len() == 2)
    );
    assert!(
        folded
            .iter()
            .any(|entry| entry.sources == [1] && entry.marked && entry.clause.len() == 1)
    );
}

#[test]
fn square_never_invents_an_agreement_under_one_guard() {
    let (a, b, c) = (atom("A"), atom("B"), atom("C"));
    let mut rows = Vec::new();
    for x in [a.clone(), not(a)] {
        for y in [b.clone(), not(b.clone())] {
            rows.push(implies(Formula::And(vec![x.clone(), y]), c.clone()));
        }
    }
    assert!(added(&rows, Some(0)).is_empty());
}
