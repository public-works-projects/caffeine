//! Unit projection of original CNF, with no products. Absent units
//! cannot be marked by a local atomic citation. A false clause is
//! tracked separately because conjunction discards all other cells.
use crate::syntax::{Atom, Formula};
use std::collections::BTreeSet;

type Literal<'a> = (bool, Atom<'a>);

#[derive(Clone)]
pub(crate) enum Units<'a> {
    False,
    Cells(BTreeSet<Literal<'a>>),
}

impl<'a> Units<'a> {
    fn of(formula: &Formula<'a>) -> [Self; 2] {
        match formula {
            Formula::False => [Self::False, Self::neutral(true)],
            Formula::Atomic(atom) => {
                [true, false].map(|s| Self::Cells(BTreeSet::from([(s, atom.clone())])))
            }
            Formula::Not(f) => {
                let [p, n] = Self::of(f);
                [n, p]
            }
            Formula::And(parts) | Formula::Or(parts) => {
                let and = matches!(formula, Formula::And(_));
                parts
                    .iter()
                    .fold([Self::neutral(and), Self::neutral(!and)], |[p, n], f| {
                        let [a, b] = Self::of(f);
                        [p.join(a, and), n.join(b, !and)]
                    })
            }
            Formula::Implies(a, b) => {
                let [p, n] = Self::of(a);
                let [q, m] = Self::of(b);
                [n.join(q, false), p.join(m, true)]
            }
            Formula::Iff(a, b) => {
                let [p, n] = Self::of(a);
                let [q, m] = Self::of(b);
                [
                    n.clone()
                        .join(q.clone(), false)
                        .join(p.clone().join(m.clone(), false), true),
                    p.join(q, false).join(n.join(m, false), true),
                ]
            }
        }
    }

    fn neutral(and: bool) -> Self {
        if and {
            Self::Cells(BTreeSet::new())
        } else {
            Self::False
        }
    }

    fn join(self, other: Self, and: bool) -> Self {
        match (self, other, and) {
            (Self::False, _, true) | (_, Self::False, true) => Self::False,
            (Self::False, cells, false) | (cells, Self::False, false) => cells,
            (Self::Cells(mut left), Self::Cells(mut right), true) => {
                if left.len() < right.len() {
                    std::mem::swap(&mut left, &mut right);
                }
                left.extend(right);
                Self::Cells(left)
            }
            (Self::Cells(mut left), Self::Cells(mut right), false) => {
                if left.len() > right.len() {
                    std::mem::swap(&mut left, &mut right);
                }
                left.retain(|literal| right.contains(literal));
                Self::Cells(left)
            }
        }
    }

    pub(crate) fn contains(&self, literal: &Literal<'a>) -> bool {
        matches!(self, Self::Cells(cells) if cells.contains(literal))
    }
}

impl<'a> Units<'a> {
    pub(crate) fn views<'p>(views: impl Iterator<Item = &'p Formula<'a>>) -> Self
    where
        'a: 'p,
    {
        let mut cells = BTreeSet::new();
        for view in views {
            if let Self::Cells(part) = Self::of(view).into_iter().next().unwrap() {
                cells.extend(part);
            }
        }
        Self::Cells(cells)
    }

    pub(crate) fn binary(formula: &Formula, left: &Literal, right: &Literal) -> bool {
        left.1 != right.1 && project(formula, left, right)[0] & 8 != 0
    }
}

// Bit n denotes a source clause with exactly the literals in subset n.
// Omitted literals cannot disappear during disjunctive distribution.
fn project(f: &Formula, left: &Literal, right: &Literal) -> [u8; 2] {
    let project = |f| project(f, left, right);
    match f {
        Formula::Atomic(a) => {
            let mut signs = [0; 2];
            if *a == left.1 {
                signs[usize::from(!left.0)] |= 2;
            }
            if *a == right.1 {
                signs[usize::from(!right.0)] |= 4;
            }
            signs
        }
        Formula::False => [1, 0],
        Formula::Not(f) => {
            let [p, n] = project(f);
            [n, p]
        }
        Formula::And(parts) | Formula::Or(parts) => {
            let and = matches!(f, Formula::And(_));
            parts
                .iter()
                .fold([u8::from(!and), u8::from(and)], |[p, n], one| {
                    let [pos, neg] = project(one);
                    [join(p, pos, and), join(n, neg, !and)]
                })
        }
        Formula::Implies(a, b) => {
            let [p, n] = project(a);
            let [q, m] = project(b);
            [join(n, q, false), join(p, m, true)]
        }
        Formula::Iff(a, b) => {
            let [p, n] = project(a);
            let [q, m] = project(b);
            [
                join(join(n, q, false), join(p, m, false), true),
                join(join(p, q, false), join(n, m, false), true),
            ]
        }
    }
}

fn join(a: u8, b: u8, and: bool) -> u8 {
    if and {
        if (a | b) & 1 != 0 { 1 } else { a | b }
    } else {
        let mut out = 0;
        for i in 0..4 {
            for j in 0..4 {
                if a & (1 << i) != 0 && b & (1 << j) != 0 {
                    out |= 1 << (i | j);
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests;
