//! R-TERM-02. A bit names a position within a member's eligible list,
//! never an absolute argument index. Different members need not agree.
use super::{Budget, Call, Kind, Problem, Relation};

pub(super) fn bits(mut mask: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}

pub(super) struct Table {
    caller: usize,
    callee: usize,
    weak: Vec<u64>,
    strict: Vec<u64>,
}

impl Table {
    pub(super) fn has_smaller(&self) -> bool {
        self.strict.iter().any(|&mask| mask != 0)
    }

    // Focus a multiset split on targets competing for a single source.
    // Even when both are strict and can legally share it, this is only
    // a branching heuristic. Both inclusion and exclusion are tried.
    pub(super) fn competing(&self, masks: &[u64]) -> u64 {
        let mut seen = 0;
        let mut shared = 0;
        for j in bits(masks[self.callee]) {
            let support = self.weak[j] & masks[self.caller];
            if support.is_power_of_two() {
                shared |= seen & support;
                seen |= support;
            }
        }
        bits(masks[self.callee])
            .filter(|&j| self.weak[j] & shared != 0)
            .fold(0, |mask, j| mask | (1 << j))
    }

    pub(super) fn new(&(caller, callee, ref rows): &Call, positions: &[Vec<usize>]) -> Self {
        let mut weak = vec![];
        let mut strict = vec![];
        for &row in &positions[callee] {
            let mut same = 0;
            let mut smaller = 0;
            for (i, &column) in positions[caller].iter().enumerate() {
                match rows[row][column] {
                    Relation::Same => same |= 1 << i,
                    Relation::Smaller => smaller |= 1 << i,
                    Relation::Unknown => (),
                }
            }
            weak.push(same | smaller);
            strict.push(smaller);
        }
        Self {
            caller,
            callee,
            weak,
            strict,
        }
    }

    // Max needs support for each selected row, Min for each column.
    // Parameter choices need both. Self-calls then require the diagonal.
    fn restrict(&self, masks: &mut [u64], kind: Kind, strict: bool) -> bool {
        let a = masks[self.caller];
        let b = masks[self.callee];
        let rows = if strict { &self.strict } else { &self.weak };
        let mut sources = 0;
        let mut targets = 0;
        for j in bits(b) {
            let mut support = a & rows[j];
            if kind == Kind::Param && self.caller == self.callee {
                support &= 1 << j;
            }
            if support != 0 {
                sources |= support;
                targets |= 1 << j;
            }
        }
        if matches!(kind, Kind::Param | Kind::Min) {
            masks[self.caller] &= sources;
        }
        if kind != Kind::Min {
            masks[self.callee] &= targets;
        }
        a != masks[self.caller] || b != masks[self.callee]
    }
}

impl Problem<'_> {
    // A collection may include dozens of unchanged arguments. Try keeping
    // just the components connected to strict cells in this layer. This
    // is a presentation heuristic: the caller checks the residual again.
    pub(super) fn focused(
        &self,
        residual: &[usize],
        masks: &[u64],
        budget: &mut Budget,
    ) -> Option<Vec<u64>> {
        if masks.iter().all(|m| m.count_ones() <= 2) {
            return None;
        }
        let mut keep = vec![0; masks.len()];
        loop {
            let mut changed = false;
            for &i in residual {
                let edge = &self.tables[i];
                let (a, b) = (edge.caller, edge.callee);
                budget.spend(1 + masks[b].count_ones() as usize)?;
                for j in bits(masks[b]) {
                    let row = 1 << j;
                    let sources = edge.weak[j] & masks[a];
                    if edge.strict[j] & sources == 0 && keep[b] & row == 0 && keep[a] & sources == 0
                    {
                        continue;
                    }
                    changed |= keep[b] & row == 0 || sources & !keep[a] != 0;
                    keep[b] |= row;
                    keep[a] |= sources;
                }
            }
            if !changed {
                return (!keep.contains(&0) && keep != masks).then_some(keep);
            }
        }
    }

    pub(super) fn full(&self) -> Vec<u64> {
        self.positions
            .iter()
            .map(|p| u64::MAX >> (u64::BITS - p.len() as u32))
            .collect()
    }

    // No deletion can remove a position belonging to a solution. At a
    // fixed point the surviving sets themselves witness Max or Min.
    pub(super) fn propagate(
        &self,
        residual: &[usize],
        kind: Kind,
        strict: Option<usize>,
        masks: &mut [u64],
        budget: &mut Budget,
    ) -> Option<bool> {
        loop {
            let mut changed = false;
            for &i in residual {
                let edge = &self.tables[i];
                budget.spend(1 + masks[edge.callee].count_ones() as usize)?;
                changed |= edge.restrict(masks, kind, strict == Some(i));
                if masks[edge.caller] == 0 || masks[edge.callee] == 0 {
                    return Some(false);
                }
            }
            if !changed {
                return Some(true);
            }
        }
    }

    pub(super) fn cover(
        &self,
        residual: &[usize],
        kind: Kind,
        budget: &mut Budget,
    ) -> Option<Vec<u64>> {
        let mut possible = self.full();
        if !self.propagate(residual, kind, None, &mut possible, budget)? {
            return None;
        }
        // At least one occurrence must be strict. Trying each possible
        // witness avoids enumerating whole subsets for the two extrema.
        for &i in residual {
            let edge = &self.tables[i];
            budget.spend(1 + edge.strict.len())?;
            if !bits(possible[edge.callee]).any(|j| edge.strict[j] & possible[edge.caller] != 0) {
                continue;
            }
            let mut masks = possible.clone();
            if !self.propagate(residual, kind, Some(i), &mut masks, budget)? {
                continue;
            }
            if kind != Kind::Param {
                return Some(masks);
            }
            if let Some(answer) = self.singletons(residual, i, masks, budget) {
                return Some(answer);
            }
        }
        None
    }

    // At most one recursive decision per member. Choose the most
    // constrained undecided member, then try its positions in source order.
    fn singletons(
        &self,
        residual: &[usize],
        strict: usize,
        masks: Vec<u64>,
        budget: &mut Budget,
    ) -> Option<Vec<u64>> {
        let next = masks
            .iter()
            .enumerate()
            .filter(|(_, m)| m.count_ones() > 1)
            .min_by_key(|(_, m)| m.count_ones());
        let Some((member, &choices)) = next else {
            return Some(masks);
        };
        for i in bits(choices) {
            budget.spend(masks.len())?;
            let mut branch = masks.clone();
            branch[member] = 1 << i;
            if self.propagate(residual, Kind::Param, Some(strict), &mut branch, budget)?
                && let Some(found) = self.singletons(residual, strict, branch, budget)
            {
                return Some(found);
            }
        }
        None
    }
}
