//! R-STEPS-33. [Gentzen1935I] §II.2.21, or-elimination for a finished block.
//! Ask once whether its branches cover everything. Then each claim must
//! hold at the place of every branch. The caller names the claims and the
//! row that has each of them there. Nothing is searched for.
use super::cover::{ArmEvidence, Cover};
use super::letters::{FALSE, Lit};
use super::seeds::{Need, Source};
use super::state::{Level, NEVER, State, spend};
use super::sweep::{Question, Trial};
use super::{Approval, Cases, Core, Exhausted, RowId, Usable};
use caffeine_language::syntax::Formula;
use std::collections::{BTreeMap, BTreeSet};

// What an arm must give, its forced state if one was needed, its row, its
// place, and whether rows of that place state the claim.
type Arm<'s> = (Lit, &'s mut Option<State>, RowId, (usize, bool));

/// What every branch has, with its row in each of them.
pub struct Shared<'a> {
    pub formula: Formula<'a>,
    pub rows: Vec<RowId>,
}

/// A claim that holds outside the block.
pub struct Lifted {
    pub place: usize,
    pub cover: Cover,
    pub approval: Approval,
}

pub enum Finish {
    /// Forcing does not show that the branches cover everything.
    Open,
    /// Nor for the forms of a `match`. These are missing.
    Missing(Vec<String>),
    /// An answer for each claim, up to where the work ran out.
    Covered(Vec<Option<Lifted>>),
}

impl<'a> Core<'a> {
    pub fn finish(
        &mut self,
        places: (usize, usize, usize),
        question: (&Formula<'a>, Option<&Cases<'a>>),
        shared: &[Shared<'a>],
        usable: Usable,
        work: &mut usize,
    ) -> Result<Finish, Exhausted> {
        self.ask(places.1, |core| {
            core.finished(places, question, shared, usable, work)
        })
    }

    fn finished(
        &mut self,
        (floor, parent, block): (usize, usize, usize),
        (question, cases): (&Formula<'a>, Option<&Cases<'a>>),
        shared: &[Shared<'a>],
        usable: Usable,
        work: &mut usize,
    ) -> Result<Finish, Exhausted> {
        self.db.formula(question);
        let mut state = self.visit(parent)?;
        // No answer lies outside the innermost brace.
        let floor = state.path.iter().position(|&p| p == floor);
        let floor = floor.expect("the brace is on the path");
        #[cfg(any(test, feature = "deaf"))]
        if !shared.is_empty() {
            super::deaf::step("cover");
        }
        // [CruzFilipeEtAl2017] §2, asymmetric tautology: deny every case and force.
        // A clash says that the cases are all. Adapted: only the alternatives of
        // the question itself are split, and nothing else is tried. The paper is
        // about clauses: places, rows and equality are ours.
        let within = (floor, usable);
        let source = match cases {
            Some(cases) => match self.cover_forms(&mut state, cases, within, work)? {
                Ok(source) => source,
                Err(missing) => return Ok(Finish::Missing(missing)),
            },
            None => match self.source(&mut state, question, Need::Cover, within, work)? {
                Some(source) => source,
                None => return Ok(Finish::Open),
            },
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
        // Only an arm whose rows do not state the claim is forced.
        let mut inner: Vec<_> = places.iter().map(|_| None).collect();
        spend(work, self.posted.len())?;
        let stated = self.posted.iter().filter(|posted| !posted.known.shown);
        let homes = stated.clone().map(|p| (p.known.row, p.known.place));
        let homes: BTreeMap<_, _> = homes.collect();
        let stated: BTreeSet<_> = stated.map(|p| (p.known.place, p.part)).collect();
        let mut answers = vec![];
        for (one, (claim, needed)) in shared.iter().zip(claims) {
            #[cfg(any(test, feature = "deaf"))]
            super::deaf::step("lift");
            // One row for each branch, in their order. An implication that the
            // caller put together is no line here, and no reason either.
            let mut own = places.iter().zip(&one.rows);
            let fits = one.rows.len() == places.len()
                && own.all(|(&(place, _), row)| homes.get(row).is_none_or(|home| *home == place));
            if !fits {
                answers.push(None);
                continue;
            }
            let arms = needed.into_iter().zip(&mut inner).zip(&one.rows);
            let arms = arms.zip(&places).map(|(((n, i), &r), p)| (n, i, r, p.0));
            let said = |place| {
                let parts = self.db.parts(claim).into_iter();
                parts
                    .map(|part| (place, part))
                    .all(|part| stated.contains(&part))
            };
            let arms = arms.map(|(n, i, r, place)| (n, i, r, (place, said(place))));
            let arms: Vec<_> = arms.collect();
            match self.lifted(&state, claim, (&source, floor), arms, usable, work) {
                Ok(answer) => answers.push(answer),
                Err(Exhausted) => break,
            }
        }
        Ok(Finish::Covered(answers))
    }

    fn lifted(
        &mut self,
        state: &State,
        claim: Lit,
        (source, floor): (&Source, Level),
        arms: Vec<Arm<'_>>,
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
        for (needed, inner, row, (place, stated)) in arms {
            spend(work, 1)?;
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
            if !stated {
                let inner = match inner {
                    Some(inner) => inner,
                    None => inner.insert(self.below(state, place, work)?),
                };
                if [claim, FALSE].iter().any(|&lit| inner.level(lit) < NEVER) {
                    level = home;
                    found.push(ArmEvidence::Place(place, vec![row]));
                    continue;
                }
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
