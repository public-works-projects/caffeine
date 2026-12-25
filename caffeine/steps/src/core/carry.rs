//! R-STEPS-28. One clause that has lost all but one member forces it. The
//! mark of a citation goes through the same clause.
use super::letters::{Letters, Lit, Owner};
use super::state::{Level, NEVER, Outcome, Peak, Slot, State, Why, spend};

impl State {
    // The members that can follow, each with its place.
    fn targets(peak: Peak, lits: &[Lit]) -> impl Iterator<Item = (usize, Lit, Level)> {
        let single = peak.first == NEVER;
        let (start, end) = if single {
            (peak.at, peak.at + 1)
        } else {
            (0, lits.len())
        };
        (start..end)
            .map(move |at| {
                let level = if at == peak.at {
                    peak.second
                } else {
                    peak.first
                };
                (at, lits[at], level)
            })
            .filter(|t| t.2 < NEVER)
    }

    pub(super) fn fire(&mut self, db: &Letters, id: usize, work: &mut usize) -> Outcome {
        let clause = &db.clauses[id];
        if self.definitions_only && !matches!(clause.owner, Owner::Letter(_)) {
            return Ok(());
        }
        let peak = self.peak(db, id, work)?;
        for (_, lit, level) in Self::targets(peak, &clause.lits) {
            let slot = if clause.owns(lit) {
                Slot::Built
            } else {
                Slot::Given
            };
            self.put(lit, level, Why::Clause(id), slot);
        }
        if self.marking {
            spend(work, clause.lits.len())?;
            for &lit in &clause.lits {
                for slot in [Slot::Given, Slot::Built] {
                    let level = self.mark_of(!lit, slot).level;
                    if level < NEVER {
                        self.carry(db, id, !lit, slot, level, work)?;
                    }
                }
            }
        }
        Ok(())
    }

    // Move one mark through one clause.
    pub(super) fn carry(
        &mut self,
        db: &Letters,
        id: usize,
        premise: Lit,
        slot: Slot,
        marked: Level,
        work: &mut usize,
    ) -> Outcome {
        let clause = &db.clauses[id];
        if (clause.owns(premise) && slot == Slot::Built)
            || (self.definitions_only && !matches!(clause.owner, Owner::Letter(_)))
        {
            return Ok(());
        }
        let peak = self.peak(db, id, work)?;
        spend(work, 1)?;
        for (_, lit, level) in Self::targets(peak, &clause.lits) {
            if lit == !premise {
                continue;
            }
            let built = if clause.owns(lit) {
                Slot::Built
            } else {
                Slot::Given
            };
            let why = Why::Marked {
                clause: id,
                premise,
                slot,
            };
            self.mark(lit, level.max(marked), why, built);
        }
        Ok(())
    }
}
