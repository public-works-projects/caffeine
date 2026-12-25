//! R-STEPS-28. Follow one clash back to the rows behind it.
use super::letters::{Letters, Lit, Owner};
use super::state::{Clash, Level, NEVER, Slot, Why, spend};
use super::sweep::{Evidence, Trial};
use super::{Exhausted, RowId};
use std::collections::BTreeSet;

type Step = (Lit, Option<Slot>);

impl Trial<'_, '_> {
    /// Collect the rows behind one clash. A row used at another place also
    /// needs whatever established its suppositions here.
    pub(super) fn trace(
        &mut self,
        db: &Letters,
        clash: Clash,
        slot: Option<Slot>,
    ) -> Result<Evidence, Exhausted> {
        let mut out = Evidence::default();
        let mut seen = BTreeSet::new();
        let mut todo: Vec<Step> = vec![(!clash.lit, None), (clash.lit, slot)];
        while let Some((lit, slot)) = todo.pop() {
            if !seen.insert((lit, slot)) {
                continue;
            }
            spend(self.work, 1)?;
            let why = match slot {
                Some(slot) => self.state.mark_of(lit, slot).why,
                None if self.denied.contains(&lit) => Why::Denied,
                None => match self.stated(lit, clash.level) {
                    Some(row) => Why::Row(row),
                    None => self.state.forced[lit.index()].why,
                },
            };
            match why {
                Why::Truth | Why::Cited => {}
                Why::Denied => _ = out.denials.insert(lit),
                Why::Row(row) => {
                    out.rows.insert(row);
                    if slot.is_some() {
                        out.cited.insert(row);
                    }
                }
                Why::Clause(id) => {
                    self.premises(db, (id, lit, None, clash.level), &mut out, &mut todo);
                }
                Why::Marked {
                    clause,
                    premise,
                    slot,
                } => {
                    todo.push((premise, Some(slot)));
                    self.premises(
                        db,
                        (clause, lit, Some(premise), clash.level),
                        &mut out,
                        &mut todo,
                    );
                }
            }
        }
        Ok(out)
    }

    // Prefer the line that states a letter to a derivation of it.
    fn stated(&self, lit: Lit, bound: Level) -> Option<RowId> {
        let known = self.state.rows.get(&lit)?;
        let here = self.state.path.get(known.level)?;
        let usable = known.level <= bound && !known.shown && (self.ask.usable)(known.row, *here);
        usable.then_some(known.row)
    }

    fn premises(
        &self,
        db: &Letters,
        (id, target, marked, bound): (usize, Lit, Option<Lit>, Level),
        out: &mut Evidence,
        todo: &mut Vec<Step>,
    ) {
        let clause = &db.clauses[id];
        let mut skip = 0;
        if let Owner::Row { row, place, guards } = clause.owner {
            out.rows.insert(row);
            let level = self.state.levels.get(place).copied().unwrap_or(NEVER);
            if level <= bound {
                let here = self.state.path[level];
                if here == place || (self.ask.usable)(row, here) {
                    skip = guards;
                }
            }
        }
        for (at, &lit) in clause.lits.iter().enumerate() {
            if at >= skip && lit != target && Some(!lit) != marked {
                todo.push((!lit, None));
            }
        }
    }
}
