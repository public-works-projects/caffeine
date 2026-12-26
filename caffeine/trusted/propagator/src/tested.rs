//! Which values are tested, and where. That a tested value has one of its
//! forms is a clause that is always true, but it counts only where some line
//! tests the value. A line in one branch of a block does not count in the
//! branches beside it, so their order decides nothing.
//! Local derivation: each such clause also asks for one more letter, which
//! is given where the test counts. The letter is in no other clause, so
//! nothing follows from it but the forms.
use super::letters::{Letters, Lit, Owner, Shape};
use super::state::Level;
use super::{Core, Place};
use caffeine_language::syntax::{Atom, Term};
use caffeine_language::types::Symbol;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Tested<'a> {
    ids: BTreeMap<Term<'a>, usize>,
    // In order of creation: the value, its letter and the places that test it.
    tests: Vec<(Term<'a>, Lit, BTreeSet<usize>)>,
    // The tests in each equation.
    of: BTreeMap<usize, BTreeSet<usize>>,
    // Those in what was written since the last row.
    met: BTreeSet<usize>,
    // What a question tests counts wherever it is asked.
    asking: bool,
    asked: BTreeSet<usize>,
    /// The letters given here, and the path from which they are.
    pub given: Vec<(Lit, Level)>,
    pub path: Vec<usize>,
}

impl<'a> Letters<'a> {
    /// Say that this value is tested. None if it was known already.
    pub(super) fn test(&mut self, value: &Term<'a>) -> Option<Lit> {
        if let Some(&id) = self.tested.ids.get(value) {
            self.meet([id]);
            return None;
        }
        let id = self.tested.tests.len();
        let name = Atom::Predicate(Term::call(Symbol::sign("is"), vec![value.clone()]));
        let lit = self.fresh(Shape::Atom, Some(&name));
        self.tested.ids.insert(value.clone(), id);
        let test = (value.clone(), lit, BTreeSet::new());
        self.tested.tests.push(test);
        self.meet([id]);
        Some(lit)
    }

    fn meet(&mut self, tests: impl IntoIterator<Item = usize>) {
        for id in tests {
            self.tested.met.insert(id);
            if self.tested.asking && self.tested.asked.insert(id) {
                let lit = self.tested.tests[id].1;
                self.clause(vec![lit], Owner::Data);
            }
        }
    }

    /// An equation written again tests the same values.
    pub(super) fn again(&mut self, lit: Lit) {
        if let Some(tests) = self.tested.of.get(&lit.letter()) {
            self.meet(tests.clone());
        }
    }

    /// Note what a new equation tests.
    pub(super) fn tests_in(&mut self, lit: Lit, write: impl FnOnce(&mut Self)) {
        let before = std::mem::take(&mut self.tested.met);
        write(self);
        if !self.tested.met.is_empty() {
            let own = self.tested.met.clone();
            self.tested.of.insert(lit.letter(), own);
        }
        self.tested.met.extend(before);
    }

    /// The row just written stands at this place.
    pub(super) fn tested_at(&mut self, place: usize) {
        for id in std::mem::take(&mut self.tested.met) {
            self.tested.tests[id].2.insert(place);
        }
    }

    pub(super) fn tests(&self) -> usize {
        self.tested.tests.len()
    }

    pub(super) fn end_tests(&mut self, tests: usize, letters: usize) {
        for (value, ..) in self.tested.tests.drain(tests..) {
            self.tested.ids.remove(&value);
        }
        self.tested.of.split_off(&letters);
        self.tested.met.clear();
        self.tested.asked.clear();
        self.tested.asking = false;
    }
}

impl Core<'_> {
    /// Find the tests that count at a place, for a question asked there.
    pub(super) fn tests_at(&mut self, place: usize) {
        let path = self.path(place);
        let mut levels = BTreeMap::new();
        let mut given = vec![];
        for (_, lit, places) in &self.db.tested.tests {
            let found = places.iter().filter_map(|&at| {
                let level = levels.entry(at);
                *level.or_insert_with(|| self.counts(at, &path))
            });
            given.extend(found.min().map(|level| (*lit, level)));
        }
        let seen = self.db.tested.tests.iter().map(|test| 1 + test.2.len());
        let seen = seen.sum::<usize>() + levels.len() * path.len();
        self.allowance.0 = self.allowance.0.saturating_sub(seen);
        self.db.tested.given = given;
        self.db.tested.path = path;
        self.db.tested.asking = true;
    }

    // From where on a line at one place counts on a path. In a finished
    // block it does, but not in a branch beside the one that is open.
    fn counts(&self, place: usize, path: &[usize]) -> Option<Level> {
        let own = self.path(place);
        let shared = own.iter().zip(path).take_while(|(a, b)| a == b).count();
        let block = |place: &usize| {
            let Place { block, .. } = self.places[*place];
            block
        };
        let beside = own.get(shared).zip(path.get(shared));
        let beside = beside.is_some_and(|(a, b)| block(a).is_some() && block(a) == block(b));
        (!beside).then(|| shared - 1)
    }
}
