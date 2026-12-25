use super::*;
use crate::syntax::Term;
use crate::wide::{Budget, cnf::Compiler};

fn atom(name: &'static str) -> Atom<'static> {
    Atom::Predicate(Term {
        name,
        args: Some(vec![]),
    })
}

#[test]
fn narrow_clauses_match_distribution_in_both_polarities() {
    let a = atom("a");
    let b = atom("b");
    let f = Formula::Atomic(a.clone());
    let g = Formula::Atomic(b.clone());
    let leaves = [
        f.clone(),
        g.clone(),
        Formula::False,
        Formula::Not(Box::new(f.clone())),
    ];
    let mut roots = leaves.to_vec();
    for x in &leaves {
        for y in &leaves {
            roots.push(Formula::Iff(Box::new(x.clone()), Box::new(y.clone())));
            roots.push(Formula::Implies(Box::new(x.clone()), Box::new(y.clone())));
            roots.push(Formula::And(vec![x.clone(), y.clone()]));
            roots.push(Formula::Or(vec![x.clone(), y.clone()]));
        }
    }
    for x in &roots {
        for y in &roots {
            let mixed = Formula::Iff(Box::new(x.clone()), Box::new(y.clone()));
            for sign in [true, false] {
                let f = if sign {
                    mixed.clone()
                } else {
                    Formula::Not(Box::new(mixed.clone()))
                };
                check_projection(&f, &a, &b);
            }
        }
    }
}

fn check_projection<'a>(f: &Formula<'a>, a: &Atom<'a>, b: &Atom<'a>) {
    let mut budget = Budget::default();
    let mut compiler = Compiler::default();
    let cnf = compiler.compile(f, true, &mut budget).unwrap();
    let units = Units::views(std::iter::once(f));
    for atom in [a, b] {
        let id = compiler.atom_id(atom, &mut budget);
        for sign in [false, true] {
            assert_eq!(
                units.contains(&(sign, atom.clone())),
                id.is_some_and(|i| cnf.contains(&vec![i ^ usize::from(!sign)])),
                "{f}"
            );
        }
    }
    if let (Some(aid), Some(bid)) = (
        compiler.atom_id(a, &mut budget),
        compiler.atom_id(b, &mut budget),
    ) {
        for s in [false, true] {
            for t in [false, true] {
                let mut clause = vec![aid ^ usize::from(!s), bid ^ usize::from(!t)];
                clause.sort_unstable();
                assert_eq!(
                    Units::binary(f, &(s, a.clone()), &(t, b.clone())),
                    cnf.contains(&clause),
                    "{f}"
                );
            }
        }
    }
}
