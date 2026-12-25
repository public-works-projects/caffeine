//! R-STEPS-28. The one judge of a written line. It decides whether a claim
//! follows with the cited reason, and the outermost place where it does.
//! It knows places, rows and formulas. Messages, spans and binders stay
//! with the caller. Nothing here searches for a citation or a case split.
mod history;
mod letters;
mod places;
mod seeds;
mod state;
mod sweep;

use crate::syntax::Formula;
use letters::{Letters, TRUE};
use places::{Export, Place, Posted};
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
    /// The claim follows, but the citation plays no part.
    Idle,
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
    matched: usize,
    states: Vec<State>,
}

impl<'a> Core<'a> {
    /// Judge one line on every path from its brace to an open leaf.
    pub fn judge(
        &mut self,
        leaves: &[usize],
        line: Line<'_, 'a>,
        work: &mut usize,
    ) -> Result<Vec<Answer>, Exhausted> {
        let before = self.db.work;
        let claim = self.db.formula(line.claim);
        let (Reason::Rule(reason) | Reason::Local(reason)) = line.reason;
        let reason = self.db.formula(reason);
        self.match_new();
        state::spend(work, self.db.work - before)?;
        self.align(leaves, work)?;
        let mut states = std::mem::take(&mut self.states);
        let answers = states
            .iter_mut()
            .map(|state| self.answer(state, claim, reason, line, work))
            .collect();
        self.states = states;
        answers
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
        let given = matches!(line.reason, Reason::Rule(_));
        let Some(source) = self.source(state, reason, given, floor, line.usable, work)? else {
            return Ok(Answer {
                verdict: Verdict::Absent,
                prior: vec![],
            });
        };
        let ask = Question {
            seeds: &source.seeds,
            floor,
            mark_denial: false,
            usable: line.usable,
        };
        let proof = Trial::new(state, &ask, work).prove(&mut self.db, claim)?;
        if proof.level == NEVER && !(claim == TRUE && reason == TRUE) {
            let verdict = if proof.plain == NEVER {
                Verdict::Stalled
            } else {
                Verdict::Idle
            };
            return Ok(Answer {
                verdict,
                prior: vec![],
            });
        }
        let level = if proof.level == NEVER {
            floor
        } else {
            proof.level.max(floor)
        };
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
        })
    }

    fn stated(db: &Letters, state: &State, claim: letters::Lit, level: usize) -> Vec<RowId> {
        let rows = db.parts(claim).into_iter().map(|part| {
            let &(at, row) = state.rows.get(&part)?;
            (at <= level).then_some(row)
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
        state::spend(work, core.db.work)?;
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
