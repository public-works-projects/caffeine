//! R-STEPS-28. A verdict depends on the rows and on the question, never on
//! what was asked before. Only the clauses of the rows are kept from line to
//! line. A question forces them anew. Its letters, its clauses and those of
//! equality are taken back at its end.
use super::letters::{Letters, Shape};
use super::state::State;
use super::{Core, Exhausted};

// What the rows force by themselves is not charged to a line: a long proof
// would pay for each row again at each line. The limits on the source and
// the letters bound it, and this is far beyond both.
const KEPT: usize = 1 << 28;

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
        let mut state = self.enter(State::default(), &path, &mut KEPT.clone())?;
        state.join(&mut self.db, &mut KEPT.clone())?;
        Ok(state)
    }
}
