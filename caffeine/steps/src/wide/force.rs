//! R-STEPS-28. One signed unit closure for a denied clause.
//! [CruzFilipeEtAl2016], §2. Steps finishes it to choose a cited closing row.
//! The first cause of each sign depends only on earlier queue entries.
mod slice;

use super::*;

#[derive(Clone, Copy)]
enum Cause {
    Denial,
    Row(usize),
}

struct Pending {
    count: usize,
    xor: Lit,
    inert: bool,
}

struct Trail {
    pending: Vec<Pending>,
    opposite: Vec<Vec<usize>>,
    causes: Vec<Option<Cause>>,
    queue: Vec<Lit>,
}

pub(super) fn force(db: &[Entry], target: &Clause, budget: &mut Budget) -> Option<Outcome> {
    let mut trail = Trail::index(db, target, budget)?;
    trail.seed(db, target, budget)?;
    trail.propagate(db, budget, usize::MAX)?;
    let Some(root) = trail.closing(db, budget)? else {
        return Some(Outcome {
            clash: false,
            marked: false,
            used: Vec::new(),
        });
    };
    Some(Outcome {
        clash: true,
        marked: db[root].marked,
        used: slice::ancestors(db, root, &trail.causes, budget)?,
    })
}

// Folded clauses can only force a real literal after an auxiliary
// sign is processed. Those signs follow the original denial and unit
// seeds. If the earliest marked original row already has all its
// reasons here, folding cannot change that row or its first causes.
pub(super) fn mark_from_seeds(
    db: &[Entry],
    cut: &Clause,
    marked: usize,
    budget: &mut Budget,
) -> Option<Outcome> {
    let mut trail = Trail::index(db, cut, budget)?;
    trail.seed(db, cut, budget)?;
    let seeds = trail.queue.len();
    trail.propagate(db, budget, seeds)?;
    let clause = &db.get(marked)?.clause;
    budget.charge(clause.len())?;
    if clause.iter().any(|lit| trail.causes[lit ^ 1].is_none()) {
        return None;
    }
    Some(Outcome {
        clash: true,
        marked: true,
        used: slice::ancestors(db, marked, &trail.causes, budget)?,
    })
}

impl Trail {
    fn index(db: &[Entry], target: &Clause, budget: &mut Budget) -> Option<Self> {
        budget.charge(db.len().checked_add(1)?)?;
        // Clause members are sorted. Size the tables for both signs of
        // the largest actual atom, checking before any allocation.
        let largest = db
            .iter()
            .filter_map(|row| row.clause.last())
            .chain(target.last())
            .max();
        let slots = largest.map_or(Some(0), |lit| (lit | 1).checked_add(1))?;
        budget.charge(db.len().checked_add(slots.checked_mul(2)?)?)?;
        let mut trail = Self {
            pending: Vec::with_capacity(db.len()),
            opposite: vec![vec![]; slots],
            causes: vec![None; slots],
            queue: vec![],
        };
        for (id, entry) in db.iter().enumerate() {
            let clause = &entry.clause;
            budget.charge(clause.len().checked_mul(2)?)?;
            let mut xor = 0;
            for &lit in clause {
                xor ^= lit;
                trail.opposite[lit ^ 1].push(id);
            }
            trail.pending.push(Pending {
                count: clause.len(),
                xor,
                inert: clause.windows(2).any(|pair| pair[0] ^ 1 == pair[1]),
            });
        }
        Some(trail)
    }

    fn seed(&mut self, db: &[Entry], target: &Clause, budget: &mut Budget) -> Option<()> {
        budget.charge(db.len().checked_add(target.len())?)?;
        for &lit in target {
            self.push(lit ^ 1, Cause::Denial, budget)?;
        }
        for (id, row) in db.iter().enumerate() {
            if let [lit] = row.clause.as_slice() {
                self.push(*lit, Cause::Row(id), budget)?;
            }
        }
        Some(())
    }

    fn push(&mut self, lit: Lit, cause: Cause, budget: &mut Budget) -> Option<()> {
        if self.causes[lit].is_none() {
            budget.charge(1)?;
            self.causes[lit] = Some(cause);
            self.queue.push(lit);
        }
        Some(())
    }

    fn propagate(&mut self, db: &[Entry], budget: &mut Budget, limit: usize) -> Option<()> {
        let mut next = 0;
        while next < limit
            && let Some(&lit) = self.queue.get(next)
        {
            next += 1;
            budget.charge(self.opposite[lit].len().checked_add(1)?)?;
            for i in 0..self.opposite[lit].len() {
                let row = self.opposite[lit][i];
                let pending = &mut self.pending[row];
                pending.count -= 1;
                pending.xor ^= lit ^ 1;
                if pending.inert {
                    continue;
                }
                match pending.count {
                    1 => {
                        let head = pending.xor;
                        self.push(head, Cause::Row(row), budget)?;
                    }
                    0 => {
                        let clause = &db[row].clause;
                        budget.charge(clause.len())?;
                        // Continue past a clash. Every direction is now
                        // justified, including heads whose opposite is set.
                        for &head in clause {
                            self.push(head, Cause::Row(row), budget)?;
                        }
                    }
                    _ => {}
                }
            }
        }
        Some(())
    }

    fn closing(&self, db: &[Entry], budget: &mut Budget) -> Option<Option<usize>> {
        budget.charge(db.len())?;
        let mut ordinary = None;
        for (id, row) in self.pending.iter().enumerate() {
            if row.count == 0 {
                if db[id].marked {
                    return Some(Some(id));
                }
                ordinary.get_or_insert(id);
            }
        }
        Some(ordinary)
    }
}

#[cfg(test)]
mod tests;
