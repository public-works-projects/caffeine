//! Bounded proposal search over the checked comparison table.
use caffeine_kernel::{
    syntax::{Level, Measure},
    termination::{Relation, decreases},
};

type Call = (usize, usize, Vec<Vec<Relation>>);

const WORK: usize = 100_000;
const MAX_MEMBERS: usize = 32;
const MAX_CALLS: usize = 1024;
const MAX_PARAMETERS: usize = 64;
const MAX_LEVELS: usize = 6;
const MAX_COLLECTIONS: usize = 64;

#[derive(Clone, Copy)]
enum Kind {
    Param,
    Max,
    Min,
    Multiset,
}

struct Choices {
    positions: Vec<usize>,
    collections: Vec<Vec<usize>>,
}

impl Choices {
    fn new(indices: &[usize]) -> Self {
        let mut positions = indices.to_vec();
        positions.sort_unstable();
        positions.dedup();
        Self {
            collections: subsets(&positions),
            positions,
        }
    }

    fn len(&self, kind: Kind) -> usize {
        match kind {
            Kind::Param => self.positions.len(),
            _ => self.collections.len(),
        }
    }

    fn level(&self, kind: Kind, choice: usize) -> Level {
        match kind {
            Kind::Param => Level::Param(self.positions[choice]),
            Kind::Max => Level::Max(self.collections[choice].clone()),
            Kind::Min => Level::Min(self.collections[choice].clone()),
            Kind::Multiset => Level::Multiset(self.collections[choice].clone()),
        }
    }
}

// Include the full collection even when there are too many proper subsets.
fn subsets(positions: &[usize]) -> Vec<Vec<usize>> {
    if positions.is_empty() {
        return Vec::new();
    }
    let mut sets = vec![positions.to_vec()];
    for length in 1..positions.len() {
        let mut indices: Vec<_> = (0..length).collect();
        while sets.len() < MAX_COLLECTIONS {
            sets.push(indices.iter().map(|&i| positions[i]).collect());
            let Some(pivot) = (0..length)
                .rev()
                .find(|&i| indices[i] < positions.len() - length + i)
            else {
                break;
            };
            indices[pivot] += 1;
            for i in pivot + 1..length {
                indices[i] = indices[i - 1] + 1;
            }
        }
    }
    sets
}

pub(super) fn propose(members: &[Vec<usize>], calls: &[Call]) -> Option<Vec<Measure>> {
    if !valid_input(members, calls) {
        return None;
    }
    let choices: Vec<_> = members
        .iter()
        .map(|positions| Choices::new(positions))
        .collect();
    let residual: Vec<_> = (0..calls.len()).collect();
    // Each pass gets its own budget so difficult lexicographic choices do
    // not prevent the collection pass from trying straightforward measures.
    for kinds in [
        &[Kind::Param][..],
        &[Kind::Max, Kind::Min, Kind::Multiset, Kind::Param][..],
    ] {
        let mut search = Search {
            choices: &choices,
            calls,
            kinds,
            remaining: WORK,
        };
        let mut measures = vec![
            Measure {
                levels: Vec::new(),
                rank: 0
            };
            members.len()
        ];
        if let Ok(Some(answer)) = search.solve(&residual, &mut measures)
            && calls
                .iter()
                .all(|(a, b, rows)| decreases(&answer[*a], &answer[*b], rows))
        {
            return Some(answer);
        }
    }
    None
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

struct Search<'a> {
    choices: &'a [Choices],
    calls: &'a [Call],
    kinds: &'a [Kind],
    remaining: usize,
}

impl Search<'_> {
    fn spend(&mut self, units: usize) -> Result<(), ()> {
        self.remaining = self.remaining.checked_sub(units).ok_or(())?;
        Ok(())
    }

    fn solve(
        &mut self,
        residual: &[usize],
        measures: &mut [Measure],
    ) -> Result<Option<Vec<Measure>>, ()> {
        self.spend(residual.len() + measures.len())?;
        if let Some(ranks) = phase_ranks(self.calls, residual, measures.len()) {
            let result = measures
                .iter()
                .cloned()
                .zip(ranks)
                .map(|(mut measure, rank)| {
                    measure.rank = rank;
                    measure
                });
            return Ok(Some(result.collect()));
        }
        if measures[0].levels.len() == MAX_LEVELS {
            return Ok(None);
        }
        for &kind in self.kinds {
            if let Some(answer) = self.layer(kind, residual, measures)? {
                return Ok(Some(answer));
            }
        }
        Ok(None)
    }

    fn layer(
        &mut self,
        kind: Kind,
        residual: &[usize],
        measures: &mut [Measure],
    ) -> Result<Option<Vec<Measure>>, ()> {
        let lengths: Vec<_> = self.choices.iter().map(|pool| pool.len(kind)).collect();
        if lengths.contains(&0) {
            return Ok(None);
        }
        let mut selected = vec![0; measures.len()];
        loop {
            self.spend(measures.len())?;
            for ((measure, pool), &choice) in measures.iter_mut().zip(self.choices).zip(&selected) {
                measure.levels.push(pool.level(kind, choice));
            }
            let result = self.try_layer(residual, measures);
            for measure in measures.iter_mut() {
                measure.levels.pop();
            }
            if let Some(answer) = result? {
                return Ok(Some(answer));
            }
            if !advance(&mut selected, &lengths) {
                return Ok(None);
            }
        }
    }

    fn try_layer(
        &mut self,
        residual: &[usize],
        measures: &mut [Measure],
    ) -> Result<Option<Vec<Measure>>, ()> {
        let mut later = Vec::new();
        let calls = self.calls;
        for &index in residual {
            let (a, b, rows) = &calls[index];
            let (caller, callee) = (&measures[*a], &measures[*b]);
            let comparisons = caller
                .levels
                .iter()
                .zip(&callee.levels)
                .map(|(x, y)| x.indices().len() * y.indices().len())
                .sum::<usize>();
            self.spend(1 + rows.len() + comparisons)?;
            if decreases(caller, callee, rows) {
                continue;
            }
            // A unit phase drop tests for a weak comparison using the same
            // rule, even on self-edges. Actual phase ranks are computed later.
            let mut with_rank = caller.clone();
            with_rank.rank = 1;
            if !decreases(&with_rank, callee, rows) {
                return Ok(None);
            }
            later.push(index);
        }
        if later.len() == residual.len() {
            return Ok(None);
        }
        self.solve(&later, measures)
    }
}

fn advance(selected: &mut [usize], lengths: &[usize]) -> bool {
    for (choice, length) in selected.iter_mut().zip(lengths).rev() {
        *choice += 1;
        if *choice < *length {
            return true;
        }
        *choice = 0;
    }
    false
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
