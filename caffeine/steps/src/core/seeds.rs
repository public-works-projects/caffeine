//! R-STEPS-30. Where a citation may be used. A rule instance holds
//! everywhere. A written reason must be there already: each of its pieces
//! is a row or follows from one row alone. Chaining rows is a step of its
//! own. Only a written split may itself be forced, for a cover.
use super::letters::{Lit, Shape, TRUE};
use super::state::{Known, Level, NEVER, Slot, State, Why};
use super::sweep::{Evidence, Question, Seed, Trial};
use super::{Core, Exhausted, Usable};

#[derive(Clone, Copy)]
pub(super) enum Need {
    /// The instance of a proved rule.
    Rule,
    Written,
    /// A split may also be forced by the rows.
    Split,
}

#[derive(Default)]
pub(super) struct Source {
    pub seeds: Vec<Seed>,
    /// The rows behind a reason which is not itself a row.
    pub evidence: Evidence,
}

const BLANK: Question = Question {
    seeds: &[],
    floor: 0,
    mark_denial: false,
    usable: &|_, _| true,
};

impl Core<'_> {
    pub(super) fn source(
        &mut self,
        state: &mut State,
        reason: Lit,
        need: Need,
        (floor, usable): (Level, Usable),
        work: &mut usize,
    ) -> Result<Option<Source>, Exhausted> {
        let mut source = Source::default();
        for part in self.db.parts(reason) {
            // A vacuous part is available and marks nothing.
            if part == TRUE {
                continue;
            }
            let stated = state.rows.get(&part).filter(|known| !known.shown);
            let (level, row) = match (need, stated) {
                (Need::Rule, _) => (floor, None),
                (_, Some(&known)) => {
                    self.admit(state, known, usable, &mut source.evidence.rows);
                    (known.level, Some(known.row))
                }
                _ => {
                    let rows = &mut source.evidence;
                    let mut level = self.stands(state, part, usable, rows, work)?;
                    if let (NEVER, Need::Split) = (level, need) {
                        let ask = Question {
                            floor,
                            mark_denial: true,
                            usable,
                            ..BLANK
                        };
                        let proof = Trial::new(state, &ask, work).prove(&mut self.db, part)?;
                        rows.include(&proof.evidence);
                        level = proof.level;
                    }
                    (level, None)
                }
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

    // Prefer a line, then a piece of one, then an implication shown by a
    // deeper line. Otherwise every division must stand by itself.
    pub(super) fn stands(
        &mut self,
        state: &State,
        part: Lit,
        usable: Usable,
        used: &mut Evidence,
        work: &mut usize,
    ) -> Result<Level, Exhausted> {
        if self.by_form(part, work)? {
            return Ok(0);
        }
        let stated = state.rows.get(&part).copied();
        let source = match stated {
            Some(known) if !known.shown => stated,
            _ => match self.piece(state, part, work)? {
                Some(piece) if stated.is_none_or(|known| piece.level <= known.level) => Some(piece),
                _ => stated,
            },
        };
        if let Some(known) = source {
            self.admit(state, known, usable, &mut used.rows);
            return Ok(known.level);
        }
        let mut level = 0;
        let divisions = self.db.divisions(part);
        if divisions.is_empty() {
            return Ok(NEVER);
        }
        for division in divisions {
            level = level.max(self.stands(state, division, usable, used, work)?);
            if level == NEVER {
                break;
            }
        }
        Ok(level)
    }

    /// Whether a formula is true whatever the rows say.
    pub(super) fn by_form(&mut self, lit: Lit, work: &mut usize) -> Result<bool, Exhausted> {
        if matches!(self.db.shape(lit), Shape::Atom) {
            return Ok(false);
        }
        let mut blank = State::scratch(&mut self.db, work)?;
        let proof = Trial::new(&mut blank, &BLANK, work).prove(&mut self.db, lit)?;
        Ok(proof.plain < NEVER)
    }

    // One row alone, such as one alternative of a choice or, by the
    // definitions, one direction of an iff. The outermost and earliest row wins.
    fn piece(
        &mut self,
        state: &State,
        part: Lit,
        work: &mut usize,
    ) -> Result<Option<Known>, Exhausted> {
        let wanted = self.db.atoms(part);
        let member = match self.db.shape(part) {
            Shape::And(group) if part.negative() => {
                let stated = group.iter().filter_map(|&m| state.rows.get(&!m));
                stated.min().copied()
            }
            _ => None,
        };
        let mut rows: Vec<_> = state
            .rows
            .iter()
            .map(|(&lit, &known)| (known, lit))
            .collect();
        rows.retain(|(_, lit)| !matches!(self.db.shape(*lit), Shape::Atom));
        rows.sort_unstable();
        for (known, written) in rows {
            if member.is_some_and(|m| m.level < known.level) {
                break;
            }
            if !self.db.atoms(written).is_superset(&wanted) {
                continue;
            }
            let mut alone = State::scratch(&mut self.db, work)?;
            alone.put(written, 0, Why::Row(known.row), Slot::Given);
            alone.run(&mut self.db, None, work)?;
            let proof = Trial::new(&mut alone, &BLANK, work).prove(&mut self.db, part)?;
            if proof.plain < NEVER {
                return Ok(Some(known));
            }
        }
        Ok(member)
    }
}
