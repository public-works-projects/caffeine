//! R-STEPS-33. [Gentzen1935I] §II.2.21, or-elimination for a finished block.
//! Ask once whether its branches cover everything. Then each claim must
//! hold at the place of every branch. The caller names the claims and the
//! row that has each of them there. Nothing is searched for.
use super::cover::{ArmEvidence, Cover};
use super::letters::{FALSE, Lit};
use super::seeds::{Need, Source};
use super::state::{Level, NEVER, State};
use super::sweep::{Question, Trial};
use super::{Approval, Core, Exhausted, RowId, Usable};
use crate::syntax::Formula;

/// What every branch has, with its row in each of them.
pub(crate) struct Shared<'a> {
    pub formula: Formula<'a>,
    pub rows: Vec<RowId>,
}

/// A claim that holds outside the block.
pub(crate) struct Lifted {
    pub place: usize,
    pub cover: Cover,
    pub approval: Approval,
}

pub(crate) enum Finish {
    /// Forcing does not show that the branches cover everything.
    Open,
    /// An answer for each claim, up to where the work ran out.
    Covered(Vec<Option<Lifted>>),
}

impl<'a> Core<'a> {
    pub fn finish(
        &mut self,
        places: (usize, usize, usize),
        question: &Formula<'a>,
        shared: &[Shared<'a>],
        usable: Usable,
        work: &mut usize,
    ) -> Result<Finish, Exhausted> {
        self.ask(|core| core.finished(places, question, shared, usable, work))
    }

    fn finished(
        &mut self,
        (floor, parent, block): (usize, usize, usize),
        question: &Formula<'a>,
        shared: &[Shared<'a>],
        usable: Usable,
        work: &mut usize,
    ) -> Result<Finish, Exhausted> {
        self.db.formula(question);
        let mut state = self.visit(parent, work)?;
        // No answer lies outside the innermost brace.
        let floor = state.path.iter().position(|&p| p == floor);
        let floor = floor.expect("the brace is on the path");
        #[cfg(test)]
        if !shared.is_empty() {
            super::deaf::step("cover");
        }
        // [CruzFilipeEtAl2017] §2, asymmetric tautology: deny every case and force.
        // A clash says that the cases are all. Adapted: only the alternatives of
        // the question itself are split, and nothing else is tried.
        let Some(source) = self.source(&mut state, question, Need::Cover, (floor, usable), work)?
        else {
            return Ok(Finish::Open);
        };
        if shared.is_empty() {
            return Ok(Finish::Covered(vec![]));
        }
        if Approval::grant().is_none() {
            return Ok(Finish::Open);
        }
        let places = self.places.iter().enumerate();
        let places = places.filter(|(_, place)| place.block == Some(block));
        let places: Vec<_> = places.map(|(id, place)| (id, place.whole)).collect();
        // What a branch shows as an implication may hold further out.
        let mut claims = vec![];
        for one in shared {
            let claim = self.db.formula(&one.formula);
            let needed = places
                .iter()
                .map(|&(_, side)| self.db.or(vec![!side, claim]));
            claims.push((claim, needed.collect::<Vec<_>>()));
        }
        self.match_new();
        self.charge(work)?;
        let path = state.path.clone();
        let state = self.enter(state, &path, work)?;
        let mut inner = vec![];
        for &(place, _) in &places {
            inner.push(self.below(&state, place, work)?);
        }
        let mut answers = vec![];
        for (one, (claim, needed)) in shared.iter().zip(claims) {
            #[cfg(test)]
            super::deaf::step("lift");
            let arms = needed.into_iter().zip(&mut inner).zip(&one.rows);
            let arms = arms.zip(&places).map(|(((n, i), &r), p)| (n, i, r, p.0));
            match self.lifted(&state, claim, (&source, floor), arms, usable, work) {
                Ok(answer) => answers.push(answer),
                Err(Exhausted) => break,
            }
        }
        Ok(Finish::Covered(answers))
    }

    fn lifted<'s>(
        &mut self,
        state: &State,
        claim: Lit,
        (source, floor): (&Source, Level),
        arms: impl Iterator<Item = (Lit, &'s mut State, RowId, usize)>,
        usable: Usable,
        work: &mut usize,
    ) -> Result<Option<Lifted>, Exhausted> {
        let home = state.path.len() - 1;
        let levels = source.seeds.iter().map(|seed| seed.level);
        let mut level = levels.fold(floor, Level::max);
        let ask = Question {
            seeds: &[],
            floor: 0,
            mark_denial: false,
            usable,
        };
        let mut found = vec![];
        for (needed, inner, row, place) in arms {
            let rows = Self::stated(&self.db, state, needed, home);
            let outer = self.db.parts(needed).into_iter();
            let outer = outer.filter_map(|part| state.rows.get(&part)).max();
            if let Some(known) = outer.filter(|known| known.level < home && !rows.is_empty()) {
                level = level.max(known.level);
                found.push(ArmEvidence::Rows(rows));
                continue;
            }
            // As a rule a row says so. Only an implication that a deeper
            // row shows has to be asked.
            let said = [claim, FALSE].iter().any(|&lit| inner.level(lit) < NEVER);
            if !said {
                let proof = Trial::new(inner, &ask, work).prove(&mut self.db, claim)?;
                if proof.plain == NEVER {
                    return Ok(None);
                }
            }
            level = home;
            found.push(ArmEvidence::Place(place, vec![row]));
        }
        let mut cited = source.evidence.rows.clone();
        cited.extend(source.seeds.iter().filter_map(|seed| seed.row));
        Ok(Approval::grant().map(|approval| Lifted {
            place: state.path[level],
            cover: Cover {
                cited: cited.into_iter().collect(),
                arms: found,
            },
            approval,
        }))
    }
}
