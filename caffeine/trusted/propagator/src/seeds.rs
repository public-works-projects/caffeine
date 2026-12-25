//! R-STEPS-30. Where a citation may be used. A rule instance holds
//! everywhere. A written reason must be there already: each of its pieces
//! is a row or follows from one row, given what is supposed at that place.
//! Chaining rows is a step of its own. Only a written split may itself be forced, for a cover.
use super::letters::{Lit, Shape, TRUE};
use super::state::{Known, Level, NEVER, Slot, State, Why, spend};
use super::sweep::{Evidence, Question, Seed, Trial};
use super::{Core, Exhausted, Usable};
use caffeine_language::syntax::Formula;
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
pub(super) enum Need {
    /// The instance of a proved rule.
    Rule,
    Written,
    /// A split may also be forced by the rows.
    Split,
    /// The question of a finished block. It may be true without a split.
    Cover,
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

impl<'a> Core<'a> {
    pub(super) fn source(
        &mut self,
        state: &mut State,
        reason: &Formula<'a>,
        need: Need,
        (floor, usable): (Level, Usable),
        work: &mut usize,
    ) -> Result<Option<Source>, Exhausted> {
        let mut source = Source::default();
        let whole = self.db.formula(reason);
        let parts = self.db.parts(whole);
        // A part that the others make redundant can be used as well.
        let spare = self.absorbed(reason, whole);
        let kept = parts.len();
        for (at, part) in parts.into_iter().chain(spare).enumerate() {
            // A part true by form is available. It meets only its denial.
            if part == TRUE {
                source.seeds.push(Seed {
                    lit: part,
                    level: floor,
                    row: None,
                });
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
                    let mut rows = Evidence::default();
                    let mut level = match need {
                        Need::Cover => NEVER,
                        _ => self.stands(state, part, usable, &mut rows, work)?,
                    };
                    if level > floor && matches!(need, Need::Split | Need::Cover) {
                        let ask = Question {
                            floor,
                            mark_denial: matches!(need, Need::Split),
                            usable,
                            ..BLANK
                        };
                        let proof = Trial::new(state, &ask, work).prove(&mut self.db, part)?;
                        let (at, found) = match need {
                            Need::Cover => (proof.plain, proof.plain_evidence),
                            _ => (proof.level, proof.evidence),
                        };
                        if at < level {
                            rows = found;
                            level = at;
                        }
                    }
                    source.evidence.include(&rows);
                    (level, None)
                }
            };
            if level == NEVER {
                if at < kept {
                    return Ok(None);
                }
                continue;
            }
            source.seeds.push(Seed {
                lit: part,
                level,
                row,
            });
        }
        Ok(Some(source))
    }

    /// What definitions say holds everywhere, and a formula that names what
    /// they define counts too, where it is known. A longer reason must be
    /// known, but the definitions may be what gives it.
    pub(super) fn defined(
        &mut self,
        state: &mut State,
        (says, written, known): (&Formula<'a>, &Formula<'a>, bool),
        (floor, usable): (Level, Usable),
        work: &mut usize,
    ) -> Result<Option<Source>, Exhausted> {
        let within = (floor, usable);
        let says = self.source(state, says, Need::Rule, within, work)?;
        let mut source = says.unwrap_or_default();
        if let Some(own) = self.source(state, written, Need::Written, within, work)? {
            source.seeds.extend(own.seeds);
            source.evidence.include(&own.evidence);
            return Ok(Some(source));
        }
        if !known {
            return Ok(Some(source));
        }
        let says = source.seeds.clone();
        let ask = Question {
            seeds: &says,
            floor,
            usable,
            ..BLANK
        };
        let whole = self.db.formula(written);
        for part in self.db.parts(whole) {
            let mut rows = Evidence::default();
            let mut level = self.stands(state, part, usable, &mut rows, work)?;
            if level == NEVER {
                let proof = Trial::new(state, &ask, work).prove(&mut self.db, part)?;
                (level, rows) = (proof.level, proof.evidence);
            }
            if level == NEVER {
                return Ok(None);
            }
            source.evidence.include(&rows);
            source.seeds.push(Seed {
                lit: part,
                level,
                row: None,
            });
        }
        Ok(Some(source))
    }

    // Look at the lines first, then at what the finished blocks show.
    pub(super) fn stands(
        &mut self,
        state: &mut State,
        part: Lit,
        usable: Usable,
        used: &mut Evidence,
        work: &mut usize,
    ) -> Result<Level, Exhausted> {
        let level = self.stated_here(state, part, usable, used, work)?;
        if level < NEVER {
            return Ok(level);
        }
        let mut parts = vec![part];
        let mut at = 0;
        while let Some(&part) = parts.get(at) {
            parts.extend(self.db.divisions(part));
            at += 1;
        }
        let before = state.seen_rows;
        self.recall(state, &parts, work)?;
        if state.seen_rows == before {
            return Ok(NEVER);
        }
        self.stated_here(state, part, usable, used, work)
    }

    // Prefer a line, then a piece of one, then an implication shown by a
    // deeper line. Otherwise every division must stand by itself.
    fn stated_here(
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
        let opened = self.opened(state, part, usable, used, work)?;
        if opened < NEVER {
            return Ok(opened);
        }
        let mut level = 0;
        let divisions = self.db.divisions(part);
        if divisions.is_empty() {
            return Ok(NEVER);
        }
        for division in divisions {
            level = level.max(self.stated_here(state, division, usable, used, work)?);
            if level == NEVER {
                break;
            }
        }
        Ok(level)
    }

    // R-STEPS-35. What is supposed opens each row on its path that waits for
    // it. Neither the order of the two nor how a supposition is put together
    // matters, so `A and B` opens `A implies C` too. Only a condition of the
    // row itself is met, so suppositions do not form a chain.
    fn opened(
        &mut self,
        state: &State,
        part: Lit,
        usable: Usable,
        used: &mut Evidence,
        work: &mut usize,
    ) -> Result<Level, Exhausted> {
        let mut supposed = vec![];
        for (level, &place) in state.path.iter().enumerate() {
            let place = &self.places[place];
            let own = place.own.iter().chain(&place.loose);
            supposed.extend(own.map(|&(lit, row)| (lit, level, row)));
        }
        if supposed.is_empty() {
            return Ok(NEVER);
        }
        // One side is enough for the whole of an `or`.
        let wanted = self.db.sides(part).into_iter();
        let wanted: Vec<_> = wanted.map(|side| self.db.atoms(side)).collect();
        let rows = state.rows.iter().map(|(&lit, &known)| (known, lit));
        let mut rows: Vec<_> = rows.collect();
        rows.retain(|(_, lit)| {
            let atoms = self.db.atoms(*lit);
            wanted.iter().any(|side| side.is_subset(&atoms))
        });
        rows.sort_unstable();
        for (known, written) in rows {
            let ways = self.db.directions(written);
            let ways = ways.map_or_else(|| vec![written], Vec::from);
            let sides: BTreeSet<_> = ways.iter().flat_map(|&way| self.db.sides(way)).collect();
            spend(work, supposed.len())?;
            let mut met = supposed.iter().filter(|s| sides.contains(&!s.0)).peekable();
            if met.peek().is_none() {
                continue;
            }
            let mut alone = State::scratch(&mut self.db, work)?;
            for &(lit, level, row) in met {
                alone.put(lit, level, Why::Row(row), Slot::Given);
            }
            alone.put(written, known.level, Why::Row(known.row), Slot::Given);
            alone.run(&mut self.db, None, work)?;
            let proof = Trial::new(&mut alone, &BLANK, work).prove(&mut self.db, part)?;
            if proof.plain < NEVER {
                used.rows.extend(proof.plain_evidence.rows);
                self.admit(state, known, usable, &mut used.rows);
                return Ok(proof.plain.max(known.level));
            }
        }
        Ok(NEVER)
    }

    /// Whether a formula is true whatever the rows say.
    pub(super) fn by_form(&mut self, lit: Lit, work: &mut usize) -> Result<bool, Exhausted> {
        if matches!(self.db.shape(lit), Shape::Atom) && self.db.forms.is_empty() {
            return Ok(false);
        }
        let mut blank = State::scratch(&mut self.db, work)?;
        let proof = Trial::new(&mut blank, &BLANK, work).prove(&mut self.db, lit)?;
        Ok(proof.plain < NEVER)
    }

    // One row alone, such as some alternatives of a choice or, by the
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
                let sides: BTreeSet<_> = group.iter().map(|&m| !m).collect();
                // The row `false` has no side, and supplies no choice.
                let within = |&(&lit, _): &(&Lit, &Known)| {
                    lit != part && lit != !TRUE && self.db.sides(lit).is_subset(&sides)
                };
                let few = state.rows.iter().filter(within).map(|row| *row.1);
                // `C and D` is filed as two parts of one row.
                let one = sides.iter().filter_map(|&side| {
                    let parts = self.db.parts(side).into_iter();
                    let rows: Option<Vec<_>> = parts.map(|p| state.rows.get(&p)).collect();
                    let rows = rows?;
                    let same = rows.iter().all(|known| known.row == rows[0].row);
                    rows.into_iter().max().filter(|_| same).copied()
                });
                few.chain(one).min()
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
