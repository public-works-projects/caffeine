//! Exhaustive existence checks over small, explicit comparison tables.
//!
//! The fragment uses eligible positions and nonempty collections of distinct
//! positions in ascending order. To bound depth, keep only layers that are the
//! first strict comparison on at least one call. Deleting the other layers
//! preserves each call's first strict comparison or its all-weak prefix and
//! rank drop. There are at most as many retained layers as calls. Ranks can
//! be replaced by their order among the distinct ranks, starting at zero.
//! These bounds do not depend on the proposal search's pruning or budget.

use super::propose;
use Relation::{Same, Smaller, Unknown};
use caffeine_kernel::{
    syntax::{Level, Measure},
    termination::{Relation, decreases},
};

type Matrix = Vec<Vec<Relation>>;
type Call = (usize, usize, Matrix);

// Enumerate the grammar directly. Include one-element collections because
// the kernel reports compatibility by variant even for these collections.
fn level_choices(positions: &[usize]) -> Vec<Level> {
    let mut choices: Vec<_> = positions.iter().copied().map(Level::Param).collect();
    for bits in 1..(1 << positions.len()) {
        let indices: Vec<_> = positions
            .iter()
            .enumerate()
            .filter(|(i, _)| bits & (1 << i) != 0)
            .map(|(_, &position)| position)
            .collect();
        choices.extend([
            Level::Max(indices.clone()),
            Level::Min(indices.clone()),
            Level::Multiset(indices),
        ]);
    }
    choices
}

fn certificates(positions: &[usize], calls: usize, members: u32) -> Vec<Measure> {
    let choices = level_choices(positions);
    let mut prefixes = vec![Vec::new()];
    let mut measures = Vec::new();
    for depth in 0..=calls {
        for levels in &prefixes {
            measures.extend((0..members).map(|rank| Measure {
                levels: levels.clone(),
                rank,
            }));
        }
        if depth == calls {
            break;
        }
        let mut longer = Vec::new();
        for prefix in prefixes {
            for choice in &choices {
                let mut levels = prefix.clone();
                levels.push(choice.clone());
                longer.push(levels);
            }
        }
        prefixes = longer;
    }
    measures
}

fn matrices() -> Vec<Matrix> {
    let alphabet = [Unknown, Same, Smaller];
    (0..81)
        .map(|code| {
            let [a, b, c, d] = [1, 3, 9, 27].map(|place| alphabet[code / place % 3]);
            vec![vec![a, b], vec![c, d]]
        })
        .collect()
}

// An accepting certificate contributes the Cartesian product of the
// matrices its first and second calls admit. Encode each row in 81 bits.
fn acceptance_mask(tables: &[Matrix], caller: &Measure, callee: &Measure) -> u128 {
    tables.iter().enumerate().fold(0, |mask, (index, rows)| {
        mask | (u128::from(decreases(caller, callee, rows)) << index)
    })
}

fn cover_pairs(coverage: &mut [u128], mut first: u128, second: u128) {
    while first != 0 {
        coverage[first.trailing_zeros() as usize] |= second;
        first &= first - 1;
    }
}

fn compare_search(members: &[Vec<usize>], calls: &[Call], exists: bool) {
    let proposal = propose(members, calls);
    assert_eq!(proposal.is_some(), exists, "{members:?} {calls:?}");
    if let Some(measures) = proposal {
        assert_eq!(measures.len(), members.len());
        assert!(calls.iter().all(|(before, after, rows)| {
            decreases(&measures[*before], &measures[*after], rows)
        }));
    }
}

fn compare_tables(tables: &[Matrix], coverage: &[u128], mutual: bool) {
    let members = vec![vec![0, 1]; if mutual { 2 } else { 1 }];
    let second_member = usize::from(mutual);
    let mut proven = 0;
    for (first, row) in coverage.iter().enumerate() {
        for second in 0..tables.len() {
            let calls = [
                (0, second_member, tables[first].clone()),
                (second_member, 0, tables[second].clone()),
            ];
            let exists = row & (1 << second) != 0;
            compare_search(&members, &calls, exists);
            proven += usize::from(exists);
        }
    }
    assert!((1..tables.len().pow(2)).contains(&proven));
}

#[test]
fn all_pairs_of_two_position_self_calls_match_explicit_certificates() {
    let tables = matrices();
    let mut coverage = vec![0; tables.len()];
    for measure in certificates(&[0, 1], 2, 1) {
        let accepted = acceptance_mask(&tables, &measure, &measure);
        cover_pairs(&mut coverage, accepted, accepted);
    }
    compare_tables(&tables, &coverage, false);
}

#[test]
fn all_two_position_mutual_call_pairs_match_explicit_certificates() {
    let tables = matrices();
    let mut coverage = vec![0; tables.len()];
    let measures = certificates(&[0, 1], 2, 2);
    for a in &measures {
        for b in &measures {
            let first = acceptance_mask(&tables, a, b);
            if first != 0 {
                cover_pairs(&mut coverage, first, acceptance_mask(&tables, b, a));
            }
        }
    }
    compare_tables(&tables, &coverage, true);
}

#[test]
fn all_one_position_two_member_graphs_match_explicit_certificates() {
    let members = [vec![0], vec![0]];
    // Every compatible one-position layer compares the same cell. A
    // singleton Max, Min, or Multiset gives the same strict, weak, or
    // unknown result as Param. Any further layers repeat that result,
    // so one layer suffices whenever structural levels are present.
    let measures = certificates(&[0], 1, 2);
    let possibilities = [None, Some(Unknown), Some(Same), Some(Smaller)];
    for code in 0..256 {
        let calls: Vec<_> = [(0, 0), (0, 1), (1, 0), (1, 1)]
            .into_iter()
            .zip([1, 4, 16, 64].map(|place| possibilities[code / place % 4]))
            .filter_map(|((a, b), cell)| Some((a, b, vec![vec![cell?]])))
            .collect();
        let exists = measures.iter().any(|a| {
            measures.iter().any(|b| {
                let assignment = [a, b];
                calls
                    .iter()
                    .all(|(from, to, rows)| decreases(assignment[*from], assignment[*to], rows))
            })
        });
        compare_search(&members, &calls, exists);
    }
}
