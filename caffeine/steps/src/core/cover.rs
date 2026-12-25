//! R-STEPS-29. The author supplies the alternatives. Say whether they
//! cover every case at one place and which conditionals are rows there.
//! Never guess an additional case split.
use super::letters::Lit;
use super::seeds::Need;
use super::state::{NEVER, State};
use super::sweep::Evidence;
use super::{Core, Exhausted, Line, Reason, RowId, Usable};
use crate::syntax::Formula;

// A conditional that holds by form is not a missing consequence. It still
// needs a real subproof for a cover.
pub(crate) enum ArmEvidence {
    ByForm,
    Missing,
    // One row gives it, but none says it. Not the gap to report.
    Given,
    Rows(Vec<RowId>),
}

pub(crate) struct Cover {
    pub cited: Vec<RowId>,
    pub arms: Vec<ArmEvidence>,
}

impl<'a> Core<'a> {
    /// The rows that make a split available at this place, and its arms.
    pub fn cover(
        &mut self,
        place: usize,
        parts: &[Formula<'a>],
        supplied: bool,
        line: Line<'_, 'a>,
        work: &mut usize,
    ) -> Result<Option<Cover>, Exhausted> {
        let (Reason::Rule(split) | Reason::Local(split)) = line.reason;
        let split = self.db.formula(split);
        let claim = self.db.formula(line.claim);
        let negated: Vec<_> = parts.iter().map(|p| !self.db.formula(p)).collect();
        let needed: Vec<_> = negated
            .into_iter()
            .map(|p| self.db.or(vec![p, claim]))
            .collect();
        self.match_new();
        let mut state = self.visit(place, work)?;
        let floor = state.path.iter().position(|&p| p == line.floor);
        let floor = floor.expect("the brace is on the path");
        let need = if supplied { Need::Rule } else { Need::Split };
        let source = self.source(&mut state, split, need, (floor, line.usable), work)?;
        let Some(source) = source else {
            return Ok(None);
        };
        let mut cited = source.evidence.rows;
        cited.extend(source.seeds.iter().filter_map(|seed| seed.row));
        let arms = needed.into_iter();
        let arms = arms.map(|arm| self.arm(&state, arm, line.usable, work));
        Ok(Some(Cover {
            arms: arms.collect::<Result<_, _>>()?,
            cited: cited.into_iter().collect(),
        }))
    }

    /// Whether rows on some open path say that this case gives the claim.
    pub fn says(&mut self, part: &Formula<'a>, claim: &Formula<'a>) -> bool {
        let part = !self.db.formula(part);
        let claim = self.db.formula(claim);
        let needed = self.db.or(vec![part, claim]);
        self.match_new();
        let depth = |state: &State| state.path.len().saturating_sub(1);
        let mut states = self.states.iter();
        states.any(|state| !Self::stated(&self.db, state, needed, depth(state)).is_empty())
    }

    fn arm(
        &mut self,
        state: &State,
        needed: Lit,
        usable: Usable,
        work: &mut usize,
    ) -> Result<ArmEvidence, Exhausted> {
        if self.by_form(needed, work)? {
            return Ok(ArmEvidence::ByForm);
        }
        let rows = Self::stated(&self.db, state, needed, state.path.len() - 1);
        if !rows.is_empty() {
            return Ok(ArmEvidence::Rows(rows));
        }
        let level = self.stands(state, needed, usable, &mut Evidence::default(), work)?;
        Ok(if level < NEVER {
            ArmEvidence::Given
        } else {
            ArmEvidence::Missing
        })
    }
}
