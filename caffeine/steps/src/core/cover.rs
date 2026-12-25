//! R-STEPS-29. The author supplies the alternatives. A cover holds if the
//! split is available and each case gives the claim: by one row that says
//! so, or by a place that supposes just that case. Never guess a split.
//! A split may serve although the claim holds without it. The caller warns.
use super::letters::Lit;
use super::letters::TRUE;
use super::seeds::{Need, Source};
use super::state::{Level, NEVER, State};
use super::sweep::{Evidence, Question, Trial};
use super::{Core, Exhausted, Line, Reason, RowId, Usable};
use crate::syntax::Formula;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum ArmEvidence {
    // A case that is the claim, or an identity, needs a proof of its own.
    ByForm,
    Missing,
    // One row gives it, but none says it. Not the gap to report.
    Given,
    Rows(Vec<RowId>),
    // The claim holds at this place, which supposes the case.
    Place(usize, Vec<RowId>),
}

pub(crate) struct Cover {
    pub cited: Vec<RowId>,
    pub arms: Vec<ArmEvidence>,
}

impl<'a> Core<'a> {
    /// The places that suppose the cited cases: a whole block, one case
    /// for each, or else the flat suppositions there are.
    pub(super) fn arms(&self, state: &State, sides: &[Lit], floor: Level) -> Vec<Option<usize>> {
        let mut blocks = BTreeMap::<_, Vec<usize>>::new();
        let mut flat = vec![None; sides.len()];
        for (id, place) in self.places.iter().enumerate() {
            let level = |parent| state.path.iter().position(|&p| p == parent);
            // Inside a case its own block is not finished.
            let level = place.parent.and_then(level);
            let Some(level) = level.filter(|&level| level >= floor) else {
                continue;
            };
            if let Some(block) = place.block {
                let key = (level, std::cmp::Reverse(block));
                blocks.entry(key).or_default().push(id);
                continue;
            }
            for (side, found) in sides.iter().zip(&mut flat) {
                if place.whole == *side && found.is_none_or(|old| (level, id) < old) {
                    *found = Some((level, id));
                }
            }
        }
        let whole = |mut left: Vec<usize>| {
            if left.len() != sides.len() {
                return None;
            }
            let arms = sides.iter().map(|&side| {
                let at = |&place: &usize| self.places[place].whole == side;
                let arm = left.iter().position(at)?;
                Some(Some(left.remove(arm)))
            });
            arms.collect::<Option<Vec<_>>>()
        };
        let found = blocks.into_values().find_map(whole);
        found.unwrap_or_else(|| flat.iter().map(|arm| arm.map(|(_, id)| id)).collect())
    }

    /// The place of a cover and its evidence. It has none if a case fails.
    pub(super) fn cover(
        &mut self,
        state: &mut State,
        (sides, whole, claim): (&[Formula<'a>], &Formula<'a>, Lit),
        (line, floor): (Line<'_, 'a>, Level),
        work: &mut usize,
    ) -> Result<Option<(Level, Cover)>, Exhausted> {
        let within = (floor, line.usable);
        let need = match line.reason {
            Reason::Block(..) => Need::Cover,
            _ => Need::Split,
        };
        let Some(source) = self.source(state, whole, need, within, work)? else {
            return Ok(None);
        };
        let Source { seeds, evidence } = source;
        let mut cited = evidence.rows;
        cited.extend(seeds.iter().filter_map(|seed| seed.row));
        let mut level = seeds.iter().map(|seed| seed.level).max().unwrap_or(0);
        level = level.max(floor);
        let lits: Vec<_> = sides.iter().map(|side| self.db.formula(side)).collect();
        let places = match line.reason {
            Reason::Block(_, block) => {
                let places = self.places.iter().enumerate();
                let places = places.filter(|(_, place)| place.block == Some(block));
                places.map(|(id, _)| Some(id)).collect()
            }
            _ => self.arms(state, &lits, floor),
        };
        assert_eq!(places.len(), lits.len(), "one place for each case");
        let mut arms = vec![];
        for case in lits.into_iter().zip(places) {
            let (at, arm) = self.arm(state, case, claim, line.usable, work)?;
            level = level.max(at);
            arms.push(arm);
        }
        // A claim already known needs no split. That passes only where the
        // author asked a question or wrote out each of the cases.
        let written = arms.iter().filter_map(|arm| match arm {
            ArmEvidence::Place(place, _) => Some(place),
            _ => None,
        });
        let written = written.collect::<BTreeSet<_>>().len();
        let asked = self.db.formula(whole);
        let asked = self.by_form(asked, work)?;
        let split = asked || written == arms.len() || matches!(line.reason, Reason::Block(..));
        let known = claim == TRUE || !Self::stated(&self.db, state, claim, level).is_empty();
        if known && level < NEVER && !split {
            return Ok(None);
        }
        let cited = cited.into_iter().collect();
        Ok(Some((level, Cover { cited, arms })))
    }

    fn arm(
        &mut self,
        state: &State,
        (side, place): (Lit, Option<usize>),
        claim: Lit,
        usable: Usable,
        work: &mut usize,
    ) -> Result<(Level, ArmEvidence), Exhausted> {
        let needed = self.db.or(vec![!side, claim]);
        let by_form = self.by_form(needed, work)?;
        let rows = match by_form {
            true => vec![],
            false => Self::stated(&self.db, state, needed, state.path.len() - 1),
        };
        let levels = self.db.parts(needed).into_iter();
        let level = levels.filter_map(|part| state.rows.get(&part)).max();
        let level = level.filter(|_| !rows.is_empty());
        let level = level.map_or(NEVER, |known| known.level);
        if let Some(place) = place {
            let parent = self.places[place].parent;
            let outer = state.path.iter().position(|&p| Some(p) == parent);
            let outer = outer.expect("on the path");
            if outer <= level
                && let Some(rows) = self.shown(state, place, claim, usable, work)?
            {
                return Ok((outer, ArmEvidence::Place(place, rows)));
            }
        }
        if by_form {
            return Ok((NEVER, ArmEvidence::ByForm));
        }
        if level < NEVER {
            return Ok((level, ArmEvidence::Rows(rows)));
        }
        let given = self.stands(state, needed, usable, &mut Evidence::default(), work)?;
        let arm = match given {
            NEVER => ArmEvidence::Missing,
            _ => ArmEvidence::Given,
        };
        Ok((NEVER, arm))
    }

    // Why the claim holds at another place. Prefer the lines written there.
    fn shown(
        &mut self,
        state: &State,
        place: usize,
        claim: Lit,
        usable: Usable,
        work: &mut usize,
    ) -> Result<Option<Vec<RowId>>, Exhausted> {
        let ask = Question {
            seeds: &[],
            floor: 0,
            mark_denial: false,
            usable,
        };
        let mut inner = self.below(state, place, work)?;
        let proof = Trial::new(&mut inner, &ask, work).prove(&mut self.db, claim)?;
        if proof.plain == NEVER {
            return Ok(None);
        }
        let own = self.db.parts(claim).into_iter().map(|part| {
            let mut posted = self.posted.iter();
            let here = posted.find(|p| p.known.place == place && !p.known.shown && p.part == part);
            here.map(|posted| posted.known.row)
        });
        let own = own.collect::<Option<BTreeSet<_>>>();
        let mut rows: Vec<_> = own.unwrap_or_default().into_iter().collect();
        if rows.is_empty() {
            let said = self.said(&mut inner, claim, proof.plain, usable, work)?;
            rows = said.unwrap_or_else(|| proof.plain_evidence.rows.into_iter().collect());
        }
        Ok(Some(rows))
    }
}
