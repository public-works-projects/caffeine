use super::*;
use crate::syntax::{Atom, Term};

type Form = Formula<'static>;

fn atom(name: &'static str) -> Form {
    Form::Atomic(Atom::Predicate(Term {
        name,
        args: Some(vec![]),
    }))
}

fn eval(formula: &Form, a: bool, b: bool) -> bool {
    let value = |part: &Form| eval(part, a, b);
    match formula {
        Formula::Atomic(Atom::Predicate(t)) => match t.name {
            "A" => a,
            "B" => b,
            _ => unreachable!(),
        },
        Formula::Atomic(_) => unreachable!(),
        Formula::False => false,
        Formula::Not(x) => !value(x),
        Formula::And(xs) => xs.iter().all(value),
        Formula::Or(xs) => xs.iter().any(value),
        Formula::Iff(x, y) => value(x) == value(y),
        Formula::Implies(x, y) => !value(x) || value(y),
    }
}

fn expressions() -> Vec<Form> {
    let mut forms = vec![
        atom("A"),
        atom("B"),
        Formula::False,
        Formula::Not(Box::new(atom("B"))),
    ];
    let leaves = forms.clone();
    for x in &leaves {
        for y in &leaves {
            forms.push(Formula::And(vec![x.clone(), y.clone()]));
            forms.push(Formula::Or(vec![x.clone(), y.clone()]));
            forms.push(Formula::Implies(Box::new(x.clone()), Box::new(y.clone())));
            forms.push(Formula::Iff(Box::new(x.clone()), Box::new(y.clone())));
        }
    }
    forms
}

#[test]
fn exact_signed_values_extend_each_model_without_marking_definitions() {
    let forms = expressions();
    let mut compiler = Compiler::default();
    let mut budget = Budget::default();
    let mut data = Database::default();
    for f in &forms {
        compiler.compile(f, true, &mut budget).unwrap();
    }
    // Simulate a prior fold occupying a label above all typed atoms.
    data.db.push(Entry {
        clause: vec![101],
        sources: vec![],
        marked: false,
    });
    let mut graph = Graph::new(&mut data, &compiler, &mut budget).unwrap();
    let pairs: Vec<_> = forms.iter().map(|f| graph.part(f).unwrap()).collect();
    for a in [false, true] {
        for b in [false, true] {
            let mut values = BTreeMap::from([(0, a), (2, b)]);
            for (f, &Pair(pos, neg)) in forms.iter().zip(&pairs) {
                assert!(pos > 101 && neg > 101);
                let v = eval(f, a, b);
                for (id, value) in [(pos, v), (neg, !v)] {
                    assert_eq!(*values.entry(id).or_insert(value), value);
                }
            }
            for entry in &data.db[1..] {
                assert!(!entry.marked && entry.sources.is_empty());
                assert!(
                    entry
                        .clause
                        .iter()
                        .any(|&lit| values[&(lit & !1)] != (lit & 1 != 0))
                );
            }
        }
    }
}
