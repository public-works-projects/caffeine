#![forbid(unsafe_code)]
//! R-STEPS-28. The one judge of a written line. It decides whether a claim
//! follows with the cited reason, and the outermost place where it does.
//! It knows places, rows and formulas. Messages, spans and binders stay
//! with the caller. Nothing here searches for a citation or a case split.
mod approval;
mod ask;
mod carry;
mod choice;
mod cover;
mod either;
mod equality;
mod excluded;
mod forms;
mod groups;
mod history;
mod letters;
mod lift;
mod places;
mod seeds;
mod sizes;
mod state;
mod sweep;
mod table;
mod tested;
mod trace;

pub use approval::Approval;
#[cfg(any(test, feature = "deaf"))]
pub use approval::deaf;
use ask::Allowance;
pub use ask::PROOF;
use caffeine_language::forms::Forms;
use caffeine_language::key::Key;
use caffeine_language::syntax::Formula;

pub use cover::{ArmEvidence, Cover};
pub use forms::{Cases, Shape};
use letters::{Letters, Lit, TRUE};
pub use lift::{Finish, Lifted, Shared};
use places::{Export, Place, Posted};
use seeds::Need;
pub use sizes::{Relation, Size, Sizes};
use state::{Level, NEVER, State};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use sweep::{Question, Trial};

pub type RowId = usize;

/// The step needs more work than one line may use.
#[derive(Debug)]
pub struct Exhausted;

#[derive(Clone, Copy)]
pub enum Reason<'p, 'a> {
    /// An instance of a proved rule holds at every place.
    Rule(&'p Formula<'a>),
    /// A written formula must be available from the rows.
    Local(&'p Formula<'a>),
    /// A written formula with what definitions say. The rows need not give
    /// a formula that only names one of them.
    Defined {
        says: &'p Formula<'a>,
        written: &'p Formula<'a>,
        known: bool,
    },
}

impl<'p, 'a> Reason<'p, 'a> {
    fn written(self) -> &'p Formula<'a> {
        let (Self::Rule(written) | Self::Local(written) | Self::Defined { written, .. }) = self;
        written
    }

    /// The cases that the author named, if this is an `or`.
    fn cases(self) -> Option<&'p [Formula<'a>]> {
        match (self, self.written()) {
            (Self::Local(_) | Self::Defined { .. }, Formula::Or(sides)) => Some(sides),
            _ => None,
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum Verdict {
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
        approval: Approval,
    },
}

impl Verdict {
    // Whether a citation that seems to play no part cannot be behind it.
    fn is_plain(&self, reason: Reason<'_, '_>) -> bool {
        match self {
            Self::Proven { .. } => true,
            Self::Stalled => reason.cases().is_none(),
            Self::Absent => matches!(reason, Reason::Local(_)) && reason.cases().is_none(),
            Self::Idle { .. } => false,
        }
    }

    fn proven(place: usize, cited: Vec<RowId>, partners: Vec<RowId>) -> Self {
        Approval::grant().map_or(Self::Stalled, |approval| Self::Proven {
            place,
            cited,
            partners,
            approval,
        })
    }
}

/// A claim that holds, the outermost place where it does, and why.
pub struct Held {
    pub place: usize,
    pub rows: Vec<RowId>,
    pub approval: Approval,
}

pub struct Answer {
    pub verdict: Verdict,
    /// Rows that already state every part of the claim at that place.
    pub prior: Vec<RowId>,
    /// The cited cases and what gives each. A refused line may show here
    /// which case is missing.
    pub cover: Option<Cover>,
}

impl Answer {
    fn of(verdict: Verdict) -> Self {
        Self {
            verdict,
            prior: vec![],
            cover: None,
        }
    }
}

/// Whether a row can be used at a place under that place's own binders.
pub type Usable<'p> = &'p dyn Fn(RowId, usize) -> bool;

#[derive(Clone, Copy)]
pub struct Line<'p, 'a> {
    pub claim: &'p Formula<'a>,
    pub reason: Reason<'p, 'a>,
    /// The innermost brace. No answer lies outside it.
    pub floor: usize,
    pub usable: Usable<'p>,
}

#[derive(Default)]
pub struct Core<'a> {
    db: Letters<'a>,
    places: Vec<Place>,
    posted: Vec<Posted>,
    exports: BTreeMap<Lit, Vec<Export>>,
    // Rows true by form, which say nothing to the forcing.
    truths: Vec<(usize, Key<'a>, RowId)>,
    matched: usize,
    pub allowance: Allowance,
    charged: usize,
}

impl<'a> Core<'a> {
    /// A judge that knows the data types of the file.
    pub fn new(forms: &Rc<Forms<'a>>) -> Self {
        Self {
            db: Letters::new(Rc::clone(forms)),
            ..Self::default()
        }
    }

    /// Judge one line on every path from its brace to an open leaf. If it is
    /// `brief`, do not look whether the citation gives the equations that say
    /// what the parts of values are. That can hide that it takes part, never
    /// show it, and where it may have hidden it there is no answer.
    pub fn judge(
        &mut self,
        leaves: &[usize],
        line: Line<'_, 'a>,
        brief: bool,
        work: &mut usize,
    ) -> Result<Vec<Answer>, Exhausted> {
        self.db.brief = brief;
        let answers = self.ask(line.floor, |core| core.judged(leaves, line, work));
        self.db.brief = false;
        answers
    }

    /// Whether the brief questions since the last call passed over anything. If
    /// not, the longer ones have the same answers.
    pub fn passed_over(&self) -> bool {
        self.db.hid.take()
    }

    fn judged(
        &mut self,
        leaves: &[usize],
        line: Line<'_, 'a>,
        work: &mut usize,
    ) -> Result<Vec<Answer>, Exhausted> {
        let claim = self.db.formula(line.claim);
        let reason = line.reason.written();
        self.db.formula(reason);
        if let Reason::Defined { says, .. } = line.reason {
            self.db.formula(says);
        }
        // A row under a case shows its implication once that is written.
        for side in line.reason.cases().unwrap_or_default() {
            let side = !self.db.formula(side);
            self.db.or(vec![side, claim]);
        }
        self.match_new();
        self.charge(work)?;
        let answers = leaves.iter().map(|&leaf| {
            let mut state = self.visit(leaf)?;
            let answer = self.answer(&mut state, claim, reason, line, work)?;
            match self.db.brief && self.db.hid.get() && !answer.verdict.is_plain(line.reason) {
                true => Err(Exhausted),
                false => Ok(answer),
            }
        });
        answers.collect()
    }

    // Pay for the letters that a question writes.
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
        claim: Lit,
        reason: &Formula<'a>,
        line: Line<'_, 'a>,
        work: &mut usize,
    ) -> Result<Answer, Exhausted> {
        let floor = state.path.iter().position(|&p| p == line.floor);
        let floor = floor.expect("the brace is on the path");
        let split = line.reason.cases().map(|sides| (sides, reason, claim));
        // The author named every case, so show the proof of each.
        let mut cover = None;
        if let Some(split) = split
            && let sides = split.0.iter().map(|side| self.db.formula(side))
            && let sides = sides.collect::<Vec<_>>()
            && self.arms(state, &sides, floor).iter().all(Option::is_some)
        {
            cover = self.cover(state, split, (line, floor), work)?;
        }
        let known = cover.as_ref().map_or(NEVER, |found| found.0);
        if known == floor {
            return Ok(self.covered(state, claim, cover.expect("a cover")));
        }
        if claim == TRUE {
            let answer = Answer::of(self.restated(state, floor, line));
            let cover = cover.filter(|found| found.0 < NEVER);
            return Ok(match (&answer.verdict, cover) {
                (Verdict::Proven { .. }, _) | (_, None) => answer,
                (_, Some(found)) => self.covered(state, claim, found),
            });
        }
        let hidden = self.reach(state, claim, work)?;
        let found = self.forced(state, claim, reason, (line, floor), work);
        state.restore(hidden);
        let (verdict, sides) = found?;
        let level = match verdict {
            Verdict::Proven { place, .. } => state.path.iter().position(|&p| p == place),
            _ => None,
        };
        let level = level.unwrap_or(NEVER);
        if let Some(split) = split
            && cover.is_none()
            && (sides || level > floor)
        {
            cover = self.cover(state, split, (line, floor), work)?;
        }
        if let Some(found) = cover.take_if(|found| found.0 < NEVER && found.0 <= level) {
            return Ok(self.covered(state, claim, found));
        }
        let mut answer = Answer::of(verdict);
        if level < NEVER {
            answer.prior = Self::stated(&self.db, state, claim, level);
        } else {
            answer.cover = cover.map(|found| found.1);
        }
        Ok(answer)
    }

    fn covered(&self, state: &State, claim: Lit, (level, cover): (Level, Cover)) -> Answer {
        let rows = cover.arms.iter().flat_map(|arm| match arm {
            ArmEvidence::Rows(rows) | ArmEvidence::Place(_, rows) => rows.as_slice(),
            _ => &[],
        });
        let rows: BTreeSet<_> = rows.copied().collect();
        let cited = cover.cited.clone();
        let verdict = Verdict::proven(state.path[level], cited, rows.into_iter().collect());
        if verdict == Verdict::Stalled {
            return Answer::of(verdict);
        }
        Answer {
            verdict,
            prior: Self::stated(&self.db, state, claim, level),
            cover: Some(cover),
        }
    }

    // Also say whether only the sides of the cited `or`, one by one, give
    // the claim.
    fn forced(
        &mut self,
        state: &mut State,
        claim: Lit,
        reason: &Formula<'a>,
        (line, floor): (Line<'_, 'a>, Level),
        work: &mut usize,
    ) -> Result<(Verdict, bool), Exhausted> {
        let within = (floor, line.usable);
        let source = match line.reason {
            Reason::Rule(_) => self.source(state, reason, Need::Rule, within, work)?,
            Reason::Local(_) => self.source(state, reason, Need::Written, within, work)?,
            Reason::Defined { says, known, .. } => {
                self.defined(state, (says, reason, known), within, work)?
            }
        };
        let Some(source) = source else {
            return Ok((Verdict::Absent, false));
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
            let verdict = match proof.plain {
                NEVER => Verdict::Stalled,
                plain => Verdict::Idle {
                    place: state.path[plain.max(floor)],
                },
            };
            return Ok((verdict, false));
        }
        let mut cited = proof.evidence.cited;
        cited.extend(&source.evidence.rows);
        let mut partners = proof.evidence.rows;
        partners.retain(|row| !cited.contains(row));
        let place = state.path[proof.level.max(floor)];
        let (cited, partners) = (cited.into_iter(), partners.into_iter());
        let verdict = Verdict::proven(place, cited.collect(), partners.collect());
        Ok((verdict, split))
    }

    // Forcing adds nothing to a claim true by form. It stands if the
    // citation states that same claim, and nothing else helps it.
    fn restated(&self, state: &State, floor: usize, line: Line<'_, 'a>) -> Verdict {
        let claim = Key::of(line.claim);
        let same = Key::of(line.reason.written()) == claim;
        let place = state.path[floor];
        if let Reason::Rule(_) = line.reason {
            return match same {
                true => Verdict::proven(place, vec![], vec![]),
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
            Some((level, row)) => Verdict::proven(state.path[level], vec![row], vec![]),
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
    ) -> Result<Option<Held>, Exhausted> {
        self.ask(home, |core| core.held(home, line, supplied, work))
    }

    fn held(
        &mut self,
        home: usize,
        line: Line<'_, 'a>,
        supplied: bool,
        work: &mut usize,
    ) -> Result<Option<Held>, Exhausted> {
        let claim = self.db.formula(line.claim);
        let rule = line.reason.written();
        self.db.formula(rule);
        self.match_new();
        self.charge(work)?;
        let mut state = self.visit(home)?;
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
        if proof.plain == NEVER {
            return Ok(None);
        }
        let place = state.path[proof.plain];
        let rows = self.said(&mut state, claim, proof.plain, line.usable, work)?;
        let rows = rows.unwrap_or_else(|| proof.plain_evidence.rows.into_iter().collect());
        Ok(Approval::grant().map(|approval| Held {
            place,
            rows,
            approval,
        }))
    }

    // Prefer the lines that state the claim to a derivation of it, or one
    // that states a side of it under what the others suppose.
    fn said(
        &self,
        state: &mut State,
        claim: Lit,
        level: Level,
        usable: Usable,
        work: &mut usize,
    ) -> Result<Option<Vec<RowId>>, Exhausted> {
        let place = state.path[level];
        let rows = Self::stated(&self.db, state, claim, level);
        if !rows.is_empty() && rows.iter().all(|&row| usable(row, place)) {
            return Ok(Some(rows));
        }
        self.reach(state, claim, work)?;
        let sides = self.db.sides(claim).into_iter();
        let known = sides.filter_map(|side| state.rows.get(&side));
        let known = known
            .filter(|known| known.level <= level && !known.shown)
            .min();
        Ok(known.map(|known| vec![known.row]))
    }

    fn stated(db: &Letters, state: &State, claim: Lit, level: usize) -> Vec<RowId> {
        let rows = db.parts(claim).into_iter().map(|part| {
            let known = state.rows.get(&part)?;
            (known.level <= level).then_some(known.row)
        });
        let mut rows = rows.collect::<Option<Vec<_>>>().unwrap_or_default();
        rows.sort_unstable();
        rows.dedup();
        rows
    }

    /// Accept a claim that follows from these formulas alone.
    pub fn confirm(
        forms: &Rc<Forms<'a>>,
        premises: &[&Formula<'a>],
        claim: &Formula<'a>,
        work: &mut usize,
    ) -> Result<Option<Approval>, Exhausted> {
        let follows = Self::follows(forms, premises, claim, work)?;
        Ok(follows.then(Approval::grant).flatten())
    }

    // The rows are these formulas alone. Each is paid for before the next.
    fn supposing(
        forms: &Rc<Forms<'a>>,
        premises: &[&Formula<'a>],
        work: &mut usize,
    ) -> Result<Self, Exhausted> {
        let mut core = Self::new(forms);
        core.place((None, None), &[]);
        for (row, premise) in premises.iter().enumerate() {
            core.post(0, premise, row);
            core.charge(work)?;
        }
        Ok(core)
    }

    /// What these headings of a `match` leave out of all that these formulas
    /// allow. It is empty if they cover everything.
    pub fn uncovered(
        forms: &Rc<Forms<'a>>,
        premises: &[&Formula<'a>],
        cases: &Cases<'a>,
        work: &mut usize,
    ) -> Result<Vec<String>, Exhausted> {
        let mut core = Self::supposing(forms, premises, work)?;
        core.ask(0, |core| {
            core.allowance.0 = *work;
            let mut state = core.visit(0)?;
            *work = core.allowance.0;
            let found = core.cover_forms(&mut state, cases, (0, &|_, _| true), work)?;
            Ok(found.err().unwrap_or_default())
        })
    }

    /// Whether the claim follows from these formulas alone.
    pub fn follows(
        forms: &Rc<Forms<'a>>,
        premises: &[&Formula<'a>],
        claim: &Formula<'a>,
        work: &mut usize,
    ) -> Result<bool, Exhausted> {
        let mut core = Self::supposing(forms, premises, work)?;
        core.ask(0, |core| {
            let claim = core.db.formula(claim);
            core.charge(work)?;
            core.allowance.0 = *work;
            let mut state = core.visit(0)?;
            *work = core.allowance.0;
            let ask = Question {
                seeds: &[],
                floor: 0,
                mark_denial: false,
                usable: &|_, _| true,
            };
            let proof = Trial::new(&mut state, &ask, work).prove(&mut core.db, claim)?;
            Ok(proof.plain < NEVER)
        })
    }
}

#[cfg(test)]
mod cases_tests;
#[cfg(test)]
mod tests;
