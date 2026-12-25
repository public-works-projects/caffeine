//! Take back one trial, or leave a place. A forced state outlives its line,
//! so only the effects of the denial are ever recomputed.
use super::letters::{Letters, Lit};
use super::state::{Clash, EMPTY, Known, Level, NEVER, Slot, State, Undo};

impl State {
    pub(super) fn note(&mut self, undo: Undo) {
        if self.trial {
            self.log.push(undo);
        }
    }

    pub fn logged(&self) -> usize {
        self.log.len()
    }

    /// Forget one trial. What was forced before it stays.
    pub fn undo_to(&mut self, db: &Letters, start: usize) {
        while self.log.len() > start {
            match self.log.pop().expect("nonempty log") {
                Undo::Mark(lit, slot, old) => self.marks[lit.index()][slot as usize] = old,
                Undo::Given(lit, old) => {
                    self.given[lit.index()] = old;
                    self.reset(db, lit, false);
                }
                Undo::Forced(lit, old) => {
                    self.forced[lit.index()] = old;
                    self.reset(db, lit, old.level == NEVER);
                }
            }
        }
    }

    fn reset(&mut self, db: &Letters, lit: Lit, restore: bool) {
        // Clauses written since the last use are read when catching up.
        let known = self.lost.len();
        for &id in db.falsifies[lit.index()]
            .iter()
            .take_while(|&&id| id < known)
        {
            self.peaks[id] = None;
            self.lost[id] -= usize::from(restore);
        }
    }

    /// Take back the rows that only one claim could reach.
    pub fn restore(&mut self, hidden: Vec<(Lit, Option<Known>)>) {
        for (part, old) in hidden.into_iter().rev() {
            match old {
                Some(known) => self.rows.insert(part, known),
                None => self.rows.remove(&part),
            };
        }
    }

    pub fn end_marks(&mut self) {
        self.marking = false;
    }

    /// Leave every place from `depth` inwards. Queued work belongs to the
    /// places being left, so none may cross a brace.
    pub fn leave(&mut self, db: &Letters, depth: Level) {
        if self.trial || !self.settled() {
            *self = Self::default();
            return;
        }
        self.path.truncate(depth);
        self.rows.retain(|_, row| row.level < depth);
        self.clash = None;
        for index in 0..self.forced.len() {
            let lit = Lit::at(index);
            let level = self.forced[index].level;
            if level != NEVER && level >= depth {
                self.forced[index] = EMPTY;
                self.reset(db, lit, true);
            }
            if self.given[index] != NEVER && self.given[index] >= depth {
                self.given[index] = NEVER;
                self.reset(db, lit, false);
            }
        }
        for lit in (0..self.forced.len()).step_by(2).map(Lit::at) {
            self.contradict(lit);
        }
    }

    // Both signs forced. The outermost such place is the plain clash.
    pub(super) fn contradict(&mut self, lit: Lit) {
        let level = self.level(lit).max(self.level(!lit));
        if level < self.clash.map_or(NEVER, |c| c.level) {
            self.clash = Some(Clash {
                level,
                lit,
                slot: Slot::Given,
            });
        }
    }
}
