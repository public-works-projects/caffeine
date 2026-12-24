use super::*;
use crate::syntax::Term;

fn predicate(name: &'static str) -> Formula<'static> {
    Formula::Atomic(Atom::Predicate(Term {
        name,
        args: Some(vec![]),
    }))
}

fn not(f: Formula<'static>) -> Formula<'static> {
    Formula::Not(Box::new(f))
}

fn iff(a: Formula<'static>, b: Formula<'static>) -> Formula<'static> {
    Formula::Iff(Box::new(a), Box::new(b))
}

fn compile(compiler: &mut Compiler<'static>, f: &Formula<'static>, positive: bool) -> Cnf {
    compiler
        .compile(f, positive, &mut Budget::default())
        .unwrap()
}

fn truth(f: &Formula<'static>, values: &[bool; 3]) -> bool {
    match f {
        Formula::False => false,
        Formula::Atomic(Atom::Predicate(term)) => {
            values[usize::from(term.name.as_bytes()[0] - b'A')]
        }
        Formula::Atomic(Atom::Equal(..)) => panic!("truth table only uses the three predicates"),
        Formula::Not(f) => !truth(f, values),
        Formula::And(parts) => parts.iter().all(|f| truth(f, values)),
        Formula::Or(parts) => parts.iter().any(|f| truth(f, values)),
        Formula::Implies(a, b) => !truth(a, values) || truth(b, values),
        Formula::Iff(a, b) => truth(a, values) == truth(b, values),
    }
}

fn clause_truth(cnf: &[Clause], values: &[bool; 3]) -> bool {
    cnf.iter()
        .all(|clause| clause.iter().any(|&lit| values[lit / 2] == (lit & 1 == 0)))
}

#[test]
fn both_polarities_agree_with_truth_tables() {
    let [a, b, c] = [predicate("A"), predicate("B"), predicate("C")];
    let small = [
        a.clone(),
        not(b.clone()),
        Formula::False,
        Formula::And(vec![]),
        Formula::Or(vec![]),
        iff(a.clone(), c.clone()),
        Formula::Or(vec![a.clone(), b]),
        Formula::And(vec![a, not(c)]),
    ];
    let mut compiler = Compiler::default();
    for (i, name) in ["A", "B", "C"].into_iter().enumerate() {
        assert_eq!(
            compile(&mut compiler, &predicate(name), true),
            [vec![i * 2]]
        );
    }
    for a in &small {
        for b in &small {
            for formula in [
                Formula::And(vec![a.clone(), b.clone(), b.clone()]),
                Formula::Or(vec![a.clone(), b.clone(), b.clone()]),
                Formula::Implies(Box::new(a.clone()), Box::new(b.clone())),
                iff(a.clone(), b.clone()),
            ] {
                for positive in [true, false] {
                    let cnf = compile(&mut compiler, &formula, positive);
                    for row in 0..8 {
                        let values = std::array::from_fn(|i| row & (1 << i) != 0);
                        assert_eq!(
                            clause_truth(&cnf, &values),
                            truth(&formula, &values) == positive
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn group_normalization_keeps_orientation_and_explicit_conflict() {
    let mut compiler = Compiler::default();
    let a = predicate("A");
    let b = predicate("B");
    let taut = Formula::Or(vec![a.clone(), not(a.clone()), b.clone()]);
    assert!(compile(&mut compiler, &taut, true).is_empty());
    assert_eq!(compiler.atoms(), 2);
    assert_eq!(
        compiler.atom_id(b.atom().unwrap(), &mut Budget::default()),
        Some(2)
    );
    let clash = Formula::And(vec![a.clone(), not(a.clone()), a.clone()]);
    assert_eq!(compile(&mut compiler, &clash, true), [vec![0], vec![1]]);
    let group = Formula::Or(vec![b, a.clone(), Formula::Or(vec![a])]);
    assert_eq!(compile(&mut compiler, &group, true), [vec![0, 2]]);
    assert_eq!(
        compile(&mut compiler, &Formula::False, true),
        [Vec::<Lit>::new()]
    );

    let a = Term {
        name: "a",
        args: None,
    };
    let b = Term {
        name: "b",
        args: None,
    };
    let left = Formula::Atomic(Atom::Equal(a.clone(), b.clone()));
    let right = Formula::Atomic(Atom::Equal(b, a));
    assert_ne!(
        compile(&mut compiler, &left, true),
        compile(&mut compiler, &right, true)
    );
    assert_eq!(compiler.atoms(), 4);
}

#[test]
fn a_tower_of_iff_with_true_does_not_repeat_subproblems() {
    let truth = not(Formula::False);
    let a = predicate("A");
    let tower = (0..96).fold(a.clone(), |body, _| iff(body, truth.clone()));
    let mut compiler = Compiler::default();
    assert_eq!(compile(&mut compiler, &tower, true), [vec![0]]);
    assert_eq!(compile(&mut compiler, &tower, false), [vec![1]]);
    assert_eq!(compiler.atoms(), 1);
}

#[test]
fn product_blowup_is_rejected_and_discarded_products_still_cost_work() {
    let names = [
        "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r",
        "s", "t", "u", "v", "w", "x", "y", "z",
    ];
    let factors: Vec<_> = names
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| Formula::And(vec![predicate(pair[0]), predicate(pair[1])]))
        .collect();
    let formula = Formula::Or(factors.clone());
    assert!(
        Compiler::default()
            .compile(&formula, true, &mut Budget::default())
            .is_none()
    );

    // Every raw clause picks a or b, then includes both complements.
    // The tautological outputs would all be empty if raw work were free.
    let mut factors = factors;
    factors.truncate(12);
    factors.push(Formula::Or(vec![not(predicate("a")), not(predicate("b"))]));
    assert!(
        Compiler::default()
            .compile(&Formula::Or(factors), true, &mut Budget::default())
            .is_none()
    );
}

#[test]
fn even_one_discarded_tautology_requires_a_clause_slot() {
    let mut budget = Budget::default();
    for _ in 0..4096 {
        budget.generated(0).unwrap();
    }
    assert!(disjunction([&vec![vec![0]], &vec![vec![1]]], &mut budget).is_none());
}
