//! R-STEPS-28. The one judge of a written line. It decides whether a claim
//! follows with the cited reason, and the outermost place where it does.
//! It knows places, rows and formulas. Messages, spans and binders stay
//! with the caller. Nothing here searches for a citation or a case split.
mod carry;
mod classes;
mod cover;
mod either;
mod equality;
mod groups;
mod history;
mod letters;
mod places;
mod seeds;
mod state;
mod sweep;
mod table;
mod trace;

use crate::key::Key;
use crate::syntax::Formula;
pub(crate) use cover::{ArmEvidence, Cover};
use letters::{Letters, TRUE};
use places::{Export, Place, Posted};
use seeds::Need;
use state::{NEVER, State};
use std::collections::BTreeMap;
use sweep::{Question, Trial};

pub(crate) type RowId = usize;

/// The step needs more work than one line may use.
#[derive(Debug)]
pub(crate) struct Exhausted;

#[derive(Clone, Copy)]
pub(crate) enum Reason<'p, 'a> {
    /// An instance of a proved rule holds at every place.
    Rule(&'p Formula<'a>),
    /// A written formula must be available from the rows.
    Local(&'p Formula<'a>),
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Verdict {
    /// The citation is not available.
    Absent,
    /// The claim does not follow by forcing.
    Stalled,
    /// The claim follows at this place, but the citation plays no part.
    Idle { place: usize },
    Proven {
        place: usize,
        cited: Vec<RowId>,
        partners: Vec<RowId>,
    },
}

pub(crate) struct Answer {
    pub verdict: Verdict,
    /// Rows that already state every part of the claim at that place.
    pub prior: Vec<RowId>,
    /// Only the sides of the cited `or`, one by one, give the claim.
    pub split: bool,
}

/// Whether a row can be used at a place under that place's own binders.
pub(crate) type Usable<'p> = &'p dyn Fn(RowId, usize) -> bool;

#[derive(Clone, Copy)]
pub(crate) struct Line<'p, 'a> {
    pub claim: &'p Formula<'a>,
    pub reason: Reason<'p, 'a>,
    /// The innermost brace. No answer lies outside it.
    pub floor: usize,
    pub usable: Usable<'p>,
}

#[derive(Default)]
pub(crate) struct Core<'a> {
    db: Letters<'a>,
    places: Vec<Place>,
    posted: Vec<Posted>,
    exports: BTreeMap<letters::Lit, Vec<Export>>,
    // Rows true by form, which say nothing to the forcing.
    truths: Vec<(usize, Key<'a>, RowId)>,
    matched: usize,
    states: Vec<State>,
    charged: usize,
}

impl<'a> Core<'a> {
    /// Judge one line on every path from its brace to an open leaf.
    pub fn judge(
        &mut self,
        leaves: &[usize],
        line: Line<'_, 'a>,
        work: &mut usize,
    ) -> Result<Vec<Answer>, Exhausted> {
        let claim = self.db.formula(line.claim);
        let (Reason::Rule(reason) | Reason::Local(reason)) = line.reason;
        let reason = self.db.formula(reason);
        self.match_new();
        self.charge(work)?;
        self.align(leaves, work)?;
        let mut states = std::mem::take(&mut self.states);
        let answers = states
            .iter_mut()
            .map(|state| self.answer(state, claim, reason, line, work))
            .collect::<Result<_, _>>()?;
        // A line that ran out of work leaves half a trial behind. Its
        // states are dropped here, so it changes nothing.
        self.states = states;
        Ok(answers)
    }

    // Pay for the letters written since the last line.
    fn charge(&mut self, work: &mut usize) -> Result<(), Exhausted> {
        let due = self.db.work - std::mem::replace(&mut self.charged, self.db.work);
        if self.db.full() {
            return Err(Exhausted);
        }
        state::spend(work, due)
    }

    fn answer(
        &mut self,
        state: &mut State,
        claim: letters::Lit,
        reason: letters::Lit,
        line: Line<'_, 'a>,
        work: &mut usize,
    ) -> Result<Answer, Exhausted> {
        let floor = state
            .path
            .iter()
            .position(|&p| p == line.floor)
            .expect("the brace is on the path");
        if claim == TRUE {
            let verdict = self.restated(state, floor, line);
            return Ok(Answer {
                verdict,
                prior: vec![],
                split: false,
            });
        }
        let need = match line.reason {
            Reason::Rule(_) => Need::Rule,
            Reason::Local(_) => Need::Written,
        };
        let Some(source) = self.source(state, reason, need, (floor, line.usable), work)? else {
            return Ok(Answer {
                verdict: Verdict::Absent,
                prior: vec![],
                split: false,
            });
        };
        let ask = Question {
            seeds: &source.seeds,
            floor,
            mark_denial: false,
            usable: line.usable,
        };
        // The author may repeat in one part what another already says.
        let mut parts = self.db.parts(claim);
        parts.extend(self.absorbed(line.claim, claim));
        let proof = Trial::new(state, &ask, work).prove_all(&mut self.db, parts)?;
        // Each side of a cited split may give the claim by itself.
        let sides = match proof.level {
            NEVER if proof.plain == NEVER => {
                self.either_row(state, claim, (line, floor), &source, work)?
            }
            NEVER => self.either_way(state, claim, (line, floor), &source, work)?,
            _ => None,
        };
        let split = sides.is_some() && proof.plain == NEVER;
        let proof = sides.unwrap_or(proof);
        if proof.level == NEVER {
            let verdict = if proof.plain == NEVER {
                Verdict::Stalled
            } else {
                Verdict::Idle {
                    place: state.path[proof.plain.max(floor)],
                }
            };
            return Ok(Answer {
                verdict,
                prior: vec![],
                split: false,
            });
        }
        let level = proof.level.max(floor);
        let mut cited = proof.evidence.cited;
        cited.extend(&source.evidence.rows);
        let mut partners = proof.evidence.rows;
        partners.retain(|row| !cited.contains(row));
        Ok(Answer {
            verdict: Verdict::Proven {
                place: state.path[level],
                cited: cited.into_iter().collect(),
                partners: partners.into_iter().collect(),
            },
            prior: Self::stated(&self.db, state, claim, level),
            split,
        })
    }

    // Forcing adds nothing to a claim true by form. It stands if the
    // citation states that same claim, and nothing else helps it.
    fn restated(&self, state: &State, floor: usize, line: Line<'_, 'a>) -> Verdict {
        let claim = Key::of(line.claim);
        let (Reason::Rule(reason) | Reason::Local(reason)) = line.reason;
        let same = Key::of(reason) == claim;
        let place = state.path[floor];
        if let Reason::Rule(_) = line.reason {
            return match same {
                true => Verdict::Proven {
                    place,
                    cited: vec![],
                    partners: vec![],
                },
                false => Verdict::Idle { place },
            };
        }
        if !same {
            return Verdict::Idle { place };
        }
        let rows = self.truths.iter().filter_map(|(at, key, row)| {
            let level = state.path.iter().position(|p| p == at)?;
            (*key == claim && (line.usable)(*row, *at)).then_some((level.max(floor), *row))
        });
        match rows.min() {
            Some((level, row)) => Verdict::Proven {
                place: state.path[level],
                cited: vec![row],
                partners: vec![],
            },
            None => Verdict::Absent,
        }
    }

    /// The outermost place on the path to `home` where a claim is true, and
    /// the rows it needs there. Without a supplied rule only rows count.
    pub fn holds(
        &mut self,
        home: usize,
        line: Line<'_, 'a>,
        supplied: bool,
        work: &mut usize,
    ) -> Result<Option<(usize, Vec<RowId>)>, Exhausted> {
        let claim = self.db.formula(line.claim);
        let (Reason::Rule(rule) | Reason::Local(rule)) = line.reason;
        let rule = self.db.formula(rule);
        self.match_new();
        if self.db.full() {
            return Err(Exhausted);
        }
        let mut state = self.visit(home, work)?;
        let source = match supplied {
            true => self.source(&mut state, rule, Need::Rule, (0, line.usable), work)?,
            false => None,
        };
        let ask = Question {
            seeds: &source.unwrap_or_default().seeds,
            floor: 0,
            mark_denial: false,
            usable: line.usable,
        };
        let proof = Trial::new(&mut state, &ask, work).prove(&mut self.db, claim)?;
        let rows = proof.plain_evidence.rows.into_iter().collect();
        Ok((proof.plain < NEVER).then(|| (state.path[proof.plain], rows)))
    }

    fn stated(db: &Letters, state: &State, claim: letters::Lit, level: usize) -> Vec<RowId> {
        let rows = db.parts(claim).into_iter().map(|part| {
            let known = state.rows.get(&part)?;
            (known.level <= level).then_some(known.row)
        });
        let mut rows = rows.collect::<Option<Vec<_>>>().unwrap_or_default();
        rows.sort_unstable();
        rows.dedup();
        rows
    }

    /// Whether the claim follows from these formulas alone.
    pub fn follows(
        premises: &[&Formula<'a>],
        claim: &Formula<'a>,
        work: &mut usize,
    ) -> Result<bool, Exhausted> {
        let mut core = Self::default();
        core.place(None, &[]);
        for (row, premise) in premises.iter().enumerate() {
            core.post(0, premise, row);
        }
        let claim = core.db.formula(claim);
        core.charge(work)?;
        core.align(&[0], work)?;
        let mut state = core.states.pop().expect("one path");
        let ask = Question {
            seeds: &[],
            floor: 0,
            mark_denial: false,
            usable: &|_, _| true,
        };
        let proof = Trial::new(&mut state, &ask, work).prove(&mut core.db, claim)?;
        Ok(proof.plain < NEVER)
    }
}

#[cfg(test)]
mod tests;
