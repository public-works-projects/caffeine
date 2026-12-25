//! R-STEPS-28. A verdict depends on the rows and on the question, never on
//! what was asked before. Only the clauses of the rows are kept from line to
//! line. A question forces them anew. Its letters, its clauses and those of
//! equality are taken back at its end.
use super::letters::{Letters, Shape};
use super::state::State;
use super::{Core, Exhausted};

/// All work on one file: what the rows and their equations give anew for
/// each question, the questions, and keeping the tree of rows. It is so high
/// that only a tangle meets it, and it keeps every file to seconds.
pub(crate) const FILE: usize = 1 << 25;

/// The work left for what the rows give by themselves. No single step pays
/// for it, since the step did not cause it.
pub(crate) struct Allowance(pub usize);

impl Default for Allowance {
    fn default() -> Self {
        Self(FILE)
    }
}

/// Where the letters stood before a question.
struct Mark<'a> {
    shapes: usize,
    clauses: usize,
    written: usize,
    names: usize,
    tested: usize,
    units: usize,
    work: usize,
    equality: super::equality::Mark<'a>,
}

impl<'a> Letters<'a> {
    fn mark(&self) -> Mark<'a> {
        Mark {
            shapes: self.shapes.len(),
            clauses: self.clauses.len(),
            written: self.written.len(),
            names: self.names.len(),
            tested: self.tests(),
            units: self.units.len(),
            work: self.work,
            equality: self.equality.mark(),
        }
    }

    fn rewind(&mut self, mark: Mark<'a>) {
        for clause in self.clauses.drain(mark.clauses..).rev() {
            for lit in clause.lits {
                self.falsifies[(!lit).index()].pop();
            }
        }
        for lit in self.written.drain(mark.written..).rev() {
            let Shape::And(group) = &self.shapes[lit.letter()] else {
                unreachable!("only groups are filed as written");
            };
            self.groups.remove(group);
            for part in group {
                self.containing.get_mut(part).map(Vec::pop);
            }
            if let Some(filed) = self.by_first.get_mut(&group[0]) {
                filed.retain(|&other| other != lit);
            }
        }
        for name in self.names.drain(mark.names..) {
            self.atoms.remove(&name);
        }
        self.end_tests(mark.tested, mark.shapes);
        self.units.truncate(mark.units);
        for shape in self.shapes.drain(mark.shapes..) {
            if let Shape::Iff(left, right) = shape {
                self.iffs.remove(&(left, right));
            }
        }
        self.order.truncate(mark.shapes);
        self.falsifies.truncate(2 * mark.shapes);
        self.work = mark.work;
        self.equality.rewind(mark.equality);
    }
}

impl<'a> Core<'a> {
    /// Answer one question from the lines at a place, then forget all that
    /// only it wrote.
    pub(super) fn ask<T>(&mut self, place: usize, question: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.db.mark();
        self.tests_at(place);
        let (posted, matched) = (self.posted.len(), self.matched);
        self.charged = mark.work;
        let answer = question(self);
        self.db.rewind(mark);
        self.posted.truncate(posted);
        self.matched = matched;
        answer
    }

    /// What holds at a place, once the letters of a question are written.
    pub(super) fn visit(&mut self, place: usize) -> Result<State, Exhausted> {
        let path = self.path(place);
        // Nothing is left once it did not suffice.
        let mut left = std::mem::take(&mut self.allowance.0);
        let mut state = self.enter(State::default(), &path, &mut left)?;
        state.join(&mut self.db, &mut left)?;
        self.allowance.0 = left;
        Ok(state)
    }
}
