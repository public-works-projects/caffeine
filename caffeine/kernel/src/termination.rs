//! R-06 TERM-CERT. Krauss & Heller, A Proof-Reconstruction Approach
//! to Termination Analysis (2009), §3, Definition 1 and Figure 2.
//! Acceptance uses only shape comparisons justified at this call site.
//! A caller checks that every selected position has a finite-tree sort.
use crate::syntax::{Level, Measure};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Smaller,
    Same,
    Unknown,
}

use Relation::{Same, Smaller, Unknown};

/// A row corresponds to a callee argument. Its columns compare that
/// argument with each caller parameter, after case specialization.
pub fn decreases(caller: &Measure, callee: &Measure, rows: &[Vec<Relation>]) -> bool {
    if caller.levels.len() != callee.levels.len() {
        return false;
    }
    let width = rows.first().map_or(0, Vec::len);
    if rows.iter().any(|r| r.len() != width) || !compatible(caller, callee, width, rows.len()) {
        return false;
    }
    for (before, after) in caller.levels.iter().zip(&callee.levels) {
        match compare(before, after, rows) {
            Smaller => return true,
            Unknown => return false,
            Same => (),
        }
    }
    callee.rank < caller.rank
}

fn compatible(a: &Measure, b: &Measure, cols: usize, rows: usize) -> bool {
    a.levels.iter().zip(&b.levels).all(|(x, y)| {
        std::mem::discriminant(x) == std::mem::discriminant(y)
            && !x.indices().is_empty()
            && !y.indices().is_empty()
            && x.indices().iter().all(|&i| i < cols)
            && y.indices().iter().all(|&i| i < rows)
    })
}

// Same here is the conservative non-increase case for a whole layer.
pub(crate) fn compare(before: &Level, after: &Level, rows: &[Vec<Relation>]) -> Relation {
    let a = before.indices();
    let b = after.indices();
    match before {
        Level::Integer(_) => Unknown,
        Level::Param(_) => rows[b[0]][a[0]],
        Level::Max(_) => cover(b, a, |j, i| rows[j][i]),
        Level::Min(_) => cover(a, b, |i, j| rows[j][i]),
        Level::Multiset(_) => multiset(a, b, rows),
    }
}

fn cover(
    targets: &[usize],
    sources: &[usize],
    cell: impl Fn(usize, usize) -> Relation,
) -> Relation {
    let mut outcome = Smaller;
    for &target in targets {
        if !sources.iter().any(|&s| cell(target, s) == Smaller) {
            if !sources.iter().any(|&s| cell(target, s) == Same) {
                return Unknown;
            }
            outcome = Same;
        }
    }
    outcome
}

// Cancel equal occurrences one for one. Each remaining callee occurrence
// must be strictly below a removed caller occurrence. A strict replacement
// may cover several children, while a retained occurrence is never reused.
fn multiset(a: &[usize], b: &[usize], rows: &[Vec<Relation>]) -> Relation {
    let mut removed = a.to_vec();
    let mut introduced = vec![];
    for &j in b {
        if let Some(k) = removed.iter().position(|&i| rows[j][i] == Same) {
            removed.swap_remove(k);
        } else {
            introduced.push(j);
        }
    }
    if introduced
        .iter()
        .any(|&j| !removed.iter().any(|&i| rows[j][i] == Smaller))
    {
        Unknown
    } else if removed.is_empty() {
        Same
    } else {
        Smaller
    }
}

#[cfg(test)]
mod tests;
