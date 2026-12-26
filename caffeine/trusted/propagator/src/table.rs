//! R-STEPS-28. [Tinelli2022Propositional] Truth tables. An iff whose sides
//! share an atom, such as `A iff (B iff not (A and C))`, can settle a letter
//! only by cases. For a few atoms its shortest consequences are defining
//! clauses, so forcing needs no case split. The bound keeps this constant.
use super::letters::{Letters, Lit, Owner, Shape, TRUE};
use std::collections::BTreeMap;

const ATOMS: usize = 4;
// How often the atoms of a group may be written in all.
const WRITTEN: usize = 16;

impl Letters<'_> {
    // `P iff (Q iff R)` is also `(P iff Q) iff R`, so a row `P iff Q` alone
    // settles it. Only three plain sides, hence two more letters at most.
    pub(super) fn associate(&mut self, iff: Lit, left: Lit, right: Lit) {
        for (one, pair) in [(left, right), (right, left)] {
            let Shape::Iff(a, b) = *self.shape(pair) else {
                continue;
            };
            if [one, a, b]
                .iter()
                .any(|&l| matches!(self.shape(l), Shape::Iff(..)))
            {
                continue;
            }
            for (near, far) in [(a, b), (b, a)] {
                if near == one {
                    continue;
                }
                let other = self.iff(one, near);
                for (x, y) in [(iff, other), (iff, !other), (!iff, other), (!iff, !other)] {
                    let z = if (x == iff) == (y == other) {
                        far
                    } else {
                        !far
                    };
                    self.clause(vec![!x, !y, z], Owner::Letter(iff.letter()));
                }
            }
        }
    }

    // `not D implies (B iff D)` repeats an atom around the iff, not in it. It
    // is `D or not B`, which forcing cannot see in the parts either.
    pub(super) fn tabulate_around(&mut self, group: Lit) {
        self.work += 1;
        let mut left = WRITTEN;
        if self.holds_iff(group, &mut left) == Some(true) {
            self.tabulate(group);
        }
    }

    // Whether an iff is written in it. None if it is long.
    fn holds_iff(&self, lit: Lit, left: &mut usize) -> Option<bool> {
        let (parts, mut found) = match self.shape(lit) {
            Shape::Atom => {
                *left = left.checked_sub(1)?;
                return Some(false);
            }
            Shape::And(parts) => (parts.clone(), false),
            Shape::Iff(one, two) => (vec![*one, *two], true),
        };
        for part in parts {
            found |= self.holds_iff(part, left)?;
        }
        Some(found)
    }

    pub(super) fn tabulate(&mut self, iff: Lit) {
        let mut counts = BTreeMap::new();
        if !self.count(iff, &mut counts) || counts.values().all(|&n| n < 2) {
            return;
        }
        // Each row looks at every atom where it is written.
        let written: usize = counts.values().sum();
        let atoms: Vec<_> = counts.into_keys().collect();
        let rows = 1 << atoms.len();
        self.work += rows * (rows + written);
        let table: Vec<_> = (0..rows).map(|row| self.truth(iff, &atoms, row)).collect();
        // A cube fixes some atoms. Smaller cubes come first.
        let mut cubes: Vec<_> = (0..rows)
            .flat_map(|fixed| (0..rows).map(move |value| (fixed, value)))
            .filter(|(fixed, value)| value & !fixed == 0)
            .collect();
        cubes.sort_by_key(|(fixed, _): &(usize, usize)| fixed.count_ones());
        for truth in [false, true] {
            let mut found: Vec<(usize, usize)> = vec![];
            for &(fixed, value) in &cubes {
                let covers = |&(f, v): &(usize, usize)| f & fixed == f && value & f == v;
                let holds = |row: usize| row & fixed != value || table[row] == truth;
                if !found.iter().any(covers) && (0..rows).all(holds) {
                    found.push((fixed, value));
                    let mut lits = vec![if truth { iff } else { !iff }];
                    lits.extend((0..atoms.len()).filter(|i| fixed >> i & 1 == 1).map(|i| {
                        let atom = Lit::at(2 * atoms[i]);
                        if value >> i & 1 == 1 { !atom } else { atom }
                    }));
                    self.clause(lits, Owner::Letter(iff.letter()));
                }
            }
        }
    }

    // False once there are too many atoms.
    fn count(&self, lit: Lit, counts: &mut BTreeMap<usize, usize>) -> bool {
        match self.shape(lit) {
            Shape::Atom => {
                *counts.entry(lit.letter()).or_insert(0) += 1;
                counts.len() <= ATOMS
            }
            Shape::And(parts) => parts.iter().all(|&part| self.count(part, counts)),
            Shape::Iff(left, right) => self.count(*left, counts) && self.count(*right, counts),
        }
    }

    fn truth(&self, lit: Lit, atoms: &[usize], row: usize) -> bool {
        let positive = match self.shape(lit) {
            _ if lit.letter() == TRUE.letter() => true,
            Shape::Atom => {
                let at = atoms.binary_search(&lit.letter()).expect("counted atom");
                row >> at & 1 == 1
            }
            Shape::And(parts) => parts.iter().all(|&part| self.truth(part, atoms, row)),
            Shape::Iff(left, right) => {
                self.truth(*left, atoms, row) == self.truth(*right, atoms, row)
            }
        };
        positive != lit.negative()
    }
}
