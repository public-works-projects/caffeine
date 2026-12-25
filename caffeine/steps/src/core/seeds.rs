//! R-STEPS-30. Where a citation may be used. A rule instance holds
//! everywhere. A written reason must be a row, one piece of a single row's
//! iff, or a choice that the rows force. An atom is never searched for.
use super::letters::{Lit, Shape, TRUE};
use super::state::{Level, NEVER, Slot, State, Why};
use super::sweep::{Evidence, Question, Seed, Trial};
use super::{Core, Exhausted, Usable};

#[derive(Default)]
pub(super) struct Source {
    pub seeds: Vec<Seed>,
    /// The rows that force a reason which is not itself a row.
    pub evidence: Evidence,
}

impl Core<'_> {
    pub(super) fn source(
        &mut self,
        state: &mut State,
        reason: Lit,
        given: bool,
        floor: Level,
        usable: Usable,
        work: &mut usize,
    ) -> Result<Option<Source>, Exhausted> {
        let mut source = Source::default();
        for part in self.db.parts(reason) {
            // A vacuous part is available and marks nothing.
            if part == TRUE {
                continue;
            }
            let (level, row) = if given {
                (floor, None)
            } else if let Some(&(level, row)) = state.rows.get(&part) {
                (level, Some(row))
            } else {
                let level = self.forced(state, part, floor, usable, &mut source, work)?;
                (level, None)
            };
            if level == NEVER {
                return Ok(None);
            }
            source.seeds.push(Seed {
                lit: part,
                level,
                row,
            });
        }
        Ok(Some(source))
    }

    fn forced(
        &mut self,
        state: &mut State,
        part: Lit,
        floor: Level,
        usable: Usable,
        source: &mut Source,
        work: &mut usize,
    ) -> Result<Level, Exhausted> {
        if let Some((level, row)) = self.piece(state, part, work)? {
            source.evidence.rows.insert(row);
            return Ok(level);
        }
        let choice = match self.db.shape(part) {
            Shape::Atom => false,
            Shape::And(_) => part.negative(),
            Shape::Iff(..) => true,
        };
        if !choice {
            return Ok(NEVER);
        }
        let ask = Question {
            seeds: &[],
            floor,
            mark_denial: true,
            usable,
        };
        let proof = Trial::new(state, &ask, work).prove(&mut self.db, part)?;
        source.evidence.include(&proof.evidence);
        Ok(proof.level)
    }

    // One row alone, by the definitions of its iff.
    fn piece(
        &mut self,
        state: &State,
        part: Lit,
        work: &mut usize,
    ) -> Result<Option<(Level, usize)>, Exhausted> {
        let mut best: Option<(Level, usize)> = None;
        for (&written, &(level, row)) in &state.rows {
            if !self.db.has_iff(written) || best.is_some_and(|(old, _)| old <= level) {
                continue;
            }
            let mut alone = State::scratch(&self.db, work)?;
            alone.put(written, 0, Why::Row(row), Slot::Given);
            alone.run(&self.db, None, work)?;
            let ask = Question {
                seeds: &[],
                floor: 0,
                mark_denial: false,
                usable: &|_, _| true,
            };
            if alone.level(part) < NEVER
                || Trial::new(&mut alone, &ask, work)
                    .prove(&mut self.db, part)?
                    .plain
                    < NEVER
            {
                best = Some((level, row));
            }
        }
        Ok(best)
    }
}
