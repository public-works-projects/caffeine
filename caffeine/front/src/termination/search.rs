//! Untrusted R-TERM-02. Reconstruct explicit levels from the call table.
//! [KraussHeller2009, §3] Remove strict calls, retaining every weak call
//! for the next layer. The kernel checks the edited proof independently.
mod multiset;
mod support;

use caffeine_kernel::{
    syntax::{Level, Measure},
    termination::{Relation, decreases},
};
use support::{Table, bits};

type Call = (usize, usize, Vec<Vec<Relation>>);

const WORK: usize = 100_000;
const MAX_MEMBERS: usize = 32;
const MAX_CALLS: usize = 1024;
const MAX_PARAMETERS: usize = u64::BITS as usize;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Param,
    Max,
    Min,
    Multiset,
}

struct Problem<'a> {
    positions: Vec<Vec<usize>>,
    calls: &'a [Call],
    tables: Vec<Table>,
}

// Each family gets its own allowance across all layers. Exhausting one
// must not prevent a different kind of certificate from being tried.
struct Budget(Option<usize>);

impl Budget {
    fn spend(&mut self, units: usize) -> Option<()> {
        self.0 = self.0?.checked_sub(units);
        self.0.map(|_| ())
    }
}

pub(super) fn propose(members: &[Vec<usize>], calls: &[Call]) -> Option<Vec<Measure>> {
    if !valid_input(members, calls) {
        return None;
    }
    let mut positions = members.to_vec();
    for indices in &mut positions {
        indices.sort_unstable();
        indices.dedup();
    }
    let tables = calls.iter().map(|c| Table::new(c, &positions)).collect();
    let problem = Problem {
        positions,
        calls,
        tables,
    };
    let answer = problem.solve(WORK).ok()?;
    calls
        .iter()
        .all(|(a, b, rows)| decreases(&answer[*a], &answer[*b], rows))
        .then_some(answer)
}

#[derive(Debug, PartialEq, Eq)]
enum Miss {
    Exhausted,
    Incompatible,
    InvalidProposal,
}

impl Problem<'_> {
    fn solve(&self, allowance: usize) -> Result<Vec<Measure>, Miss> {
        let count = self.positions.len();
        // Along a cycle with no Smaller cell, even a strict multiset
        // step would require a drop in cardinality with no way back.
        let weak: Vec<_> = (0..self.calls.len())
            .filter(|&i| !self.tables[i].has_smaller())
            .collect();
        if !weak.is_empty() && phase_ranks(self.calls, &weak, count).is_none() {
            return Err(Miss::Incompatible);
        }
        let mut result = vec![
            Measure {
                levels: vec![],
                rank: 0
            };
            count
        ];
        let mut residual: Vec<_> = (0..self.calls.len()).collect();
        let mut budgets = std::array::from_fn(|_| Budget(Some(allowance)));
        let mut presentation = Budget(Some(allowance));
        // Prepending a productive layer to any solution preserves it.
        // Each iteration removes at least one occurrence, so we need
        // neither a depth cutoff nor backtracking over earlier layers.
        loop {
            if let Some(ranks) = phase_ranks(self.calls, &residual, count) {
                for (m, rank) in result.iter_mut().zip(ranks) {
                    m.rank = rank;
                }
                return Ok(result);
            }
            let (levels, later) = self.layer(&residual, &mut budgets, &mut presentation)?;
            for (m, level) in result.iter_mut().zip(levels) {
                m.levels.push(level);
            }
            residual = later;
        }
    }

    fn layer(
        &self,
        residual: &[usize],
        budgets: &mut [Budget; 4],
        presentation: &mut Budget,
    ) -> Result<(Vec<Level>, Vec<usize>), Miss> {
        if self.positions.iter().any(Vec::is_empty) {
            return Err(Miss::Incompatible);
        }
        let kinds = [Kind::Param, Kind::Max, Kind::Min, Kind::Multiset];
        for (kind, budget) in kinds.into_iter().zip(&mut *budgets) {
            if budget.0.is_none() {
                continue;
            }
            let candidate = match kind {
                Kind::Multiset => self.multiset(residual, budget),
                _ => self.cover(residual, kind, budget),
            };
            if let Some(masks) = candidate {
                let levels = self.levels(kind, &masks);
                let later = self
                    .remaining(residual, &levels)
                    .ok_or(Miss::InvalidProposal)?;
                if let Some(focus) = self.focused(residual, &masks, presentation) {
                    let shorter = self.levels(kind, &focus);
                    if self.remaining(residual, &shorter).as_ref() == Some(&later) {
                        return Ok((shorter, later));
                    }
                }
                return Ok((levels, later));
            }
        }
        if budgets.iter().any(|b| b.0.is_none()) {
            Err(Miss::Exhausted)
        } else {
            Err(Miss::Incompatible)
        }
    }

    fn levels(&self, kind: Kind, masks: &[u64]) -> Vec<Level> {
        self.positions
            .iter()
            .zip(masks)
            .map(|(positions, &mask)| {
                let indices = bits(mask).map(|i| positions[i]);
                match kind {
                    Kind::Param => Level::Param(positions[mask.trailing_zeros() as usize]),
                    Kind::Max => Level::Max(indices.collect()),
                    Kind::Min => Level::Min(indices.collect()),
                    Kind::Multiset => Level::Multiset(indices.collect()),
                }
            })
            .collect()
    }

    // Earlier layers are weak on exactly these edges. Use the kernel
    // comparator on this layer alone, with a trial rank to recognize Same.
    fn remaining(&self, residual: &[usize], levels: &[Level]) -> Option<Vec<usize>> {
        let mut later = Vec::new();
        for &index in residual {
            let (a, b, rows) = &self.calls[index];
            match compare(&levels[*a], &levels[*b], rows) {
                Relation::Unknown => return None,
                Relation::Same => later.push(index),
                Relation::Smaller => (),
            }
        }
        (later.len() < residual.len()).then_some(later)
    }
}

fn compare(before: &Level, after: &Level, rows: &[Vec<Relation>]) -> Relation {
    let mut a = Measure {
        levels: vec![before.clone()],
        rank: 0,
    };
    let b = Measure {
        levels: vec![after.clone()],
        rank: 0,
    };
    if decreases(&a, &b, rows) {
        return Relation::Smaller;
    }
    a.rank = 1;
    if decreases(&a, &b, rows) {
        Relation::Same
    } else {
        Relation::Unknown
    }
}

fn valid_input(members: &[Vec<usize>], calls: &[Call]) -> bool {
    !members.is_empty()
        && members.len() <= MAX_MEMBERS
        && calls.len() <= MAX_CALLS
        && members.iter().all(|params| params.len() <= MAX_PARAMETERS)
        && calls.iter().all(|(a, b, rows)| {
            let (Some(caller), Some(callee)) = (members.get(*a), members.get(*b)) else {
                return false;
            };
            callee.iter().all(|&i| i < rows.len())
                && rows.first().is_none_or(|first| {
                    caller.iter().all(|&i| i < first.len())
                        && rows.iter().all(|row| row.len() == first.len())
                })
        })
}

// Remove sinks and give each caller one more than its greatest callee rank.
fn phase_ranks(calls: &[Call], residual: &[usize], count: usize) -> Option<Vec<u32>> {
    let mut outgoing = vec![0; count];
    let mut callers = vec![vec![]; count];
    for &index in residual {
        let (caller, callee, _) = calls[index];
        outgoing[caller] += 1;
        callers[callee].push(caller);
    }
    let mut ready: Vec<_> = (0..count).filter(|&i| outgoing[i] == 0).collect();
    let mut ranks = vec![0_u32; count];
    let mut visited = 0;
    while let Some(callee) = ready.pop() {
        visited += 1;
        for &caller in &callers[callee] {
            ranks[caller] = ranks[caller].max(ranks[callee] + 1);
            outgoing[caller] -= 1;
            if outgoing[caller] == 0 {
                ready.push(caller);
            }
        }
    }
    (visited == count).then_some(ranks)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod oracle;

#[cfg(test)]
mod cases;
