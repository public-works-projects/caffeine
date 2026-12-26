//! Which conditions cannot hold where a claim is still to be shown.
use super::state::{NEVER, Slot, Why};
use super::{Core, Exhausted};
use caffeine_language::syntax::Formula;

impl<'a> Core<'a> {
    /// For each condition whether the rows at a place and the denial of the
    /// claim force it to be false. No line is accepted because of it.
    pub fn excluded(
        &mut self,
        place: usize,
        claim: &Formula<'a>,
        conditions: &[&Formula<'a>],
        work: &mut usize,
    ) -> Result<Vec<bool>, Exhausted> {
        self.ask(place, |core| {
            let claim = core.db.formula(claim);
            let lits = conditions.iter().map(|test| core.db.formula(test));
            let lits: Vec<_> = lits.collect();
            core.match_new();
            core.charge(work)?;
            let mut state = core.visit(place)?;
            let level = state.path.len() - 1;
            state.put(!claim, level, Why::Denied, Slot::Given);
            state.run(&mut core.db, None, work)?;
            Ok(lits.iter().map(|&lit| state.level(!lit) < NEVER).collect())
        })
    }
}
