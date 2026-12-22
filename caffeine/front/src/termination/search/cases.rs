use super::*;
use Relation::{Same, Smaller, Unknown};

fn checked(members: &[Vec<usize>], calls: &[Call]) -> Vec<Measure> {
    let result = propose(members, calls).expect("expected a certificate");
    assert!(
        calls
            .iter()
            .all(|(a, b, rows)| decreases(&result[*a], &result[*b], rows))
    );
    result
}

#[test]
fn mutual_cycle_only_the_last_assignment_survives() {
    let members = vec![vec![0, 1, 2, 3]; 8];
    let mut rows = vec![vec![Unknown; 4]; 4];
    rows[3][3] = Smaller;
    let calls: Vec<_> = (0..8).map(|i| (i, (i + 1) % 8, rows.clone())).collect();
    let answer = checked(&members, &calls);
    assert!(answer.iter().all(|m| m.levels == [Level::Param(3)]));
}

#[test]
fn lexicographic_progress_can_take_more_than_six_layers() {
    let n = 8;
    let mut calls = vec![];
    let mut rows = vec![vec![Unknown; n]; n];
    for i in 0..n {
        rows[i][i] = Smaller;
        calls.push((0, 0, rows.clone()));
        rows[i][i] = Same;
    }
    let expected: Vec<_> = (0..n).map(Level::Param).collect();
    let result = checked(&[(0..n).collect()], &calls);
    assert_eq!(result[0].levels, expected);
    calls.reverse();
    checked(&[(0..n).collect()], &calls);
}

#[test]
fn sparse_high_indices_and_all_sixty_four_bits() {
    let mut rows = vec![vec![Unknown; 100]; 100];
    rows[99][98] = Same;
    rows[98][99] = Smaller;
    let result = checked(&[(36..100).rev().collect()], &[(0, 0, rows.clone())]);
    assert_eq!(result[0].levels, [Level::Multiset(vec![98, 99])]);
    assert!(propose(&[(35..100).collect()], &[(0, 0, rows)]).is_none());
}

#[test]
fn competing_targets_at_the_end_of_a_large_domain() {
    let mut rows = vec![vec![Unknown; 64]; 64];
    for (i, row) in rows.iter_mut().enumerate().take(61) {
        row[i] = Same;
    }
    // Position 61 duplicates the retained source of the swapped pair.
    // Keeping all 64 is impossible. Removing unrelated positions cannot help.
    rows[61][63] = Same;
    rows[62][63] = Same;
    rows[63][62] = Smaller;
    let calls = [(0, 0, rows)];
    let result = checked(&[(0..64).collect()], &calls);
    assert!(!result[0].indices().contains(&61));
}

#[test]
fn multiset_can_drop_cardinality_without_a_smaller_cell_on_that_call() {
    // f -> g retains x and loses y. g -> f replaces its only occurrence
    // by two children. The first edge is strict despite containing only Same.
    let calls = [
        (0, 1, vec![vec![Same, Unknown]]),
        (1, 0, vec![vec![Smaller], vec![Smaller]]),
    ];
    let a = Level::Multiset(vec![0, 1]);
    let b = Level::Multiset(vec![0]);
    assert_eq!(compare(&a, &b, &calls[0].2), Smaller);
    checked(&[vec![0, 1], vec![0]], &calls);
}

#[test]
fn an_unchanged_cycle_is_fatal_even_with_another_strict_call() {
    let calls = [
        (0, 1, vec![vec![Same]]),
        (1, 0, vec![vec![Same]]),
        (0, 0, vec![vec![Smaller]]),
    ];
    assert!(propose(&[vec![0], vec![0]], &calls).is_none());
}

#[test]
fn running_out_of_work_is_inconclusive() {
    let calls = [(0, 0, vec![vec![Smaller]])];
    let positions = vec![vec![0]];
    let tables = vec![Table::new(&calls[0], &positions)];
    let problem = Problem {
        positions,
        calls: &calls,
        tables,
    };
    assert_eq!(problem.solve(1), Err(Miss::Exhausted));
    assert!(problem.solve(WORK).is_ok());
}

#[test]
fn a_strict_witness_needs_support_across_parallel_calls() {
    let calls = [
        (0, 1, vec![vec![Smaller, Unknown], vec![Unknown, Same]]),
        (0, 1, vec![vec![Unknown, Unknown], vec![Unknown, Smaller]]),
        (1, 0, vec![vec![Unknown, Unknown], vec![Unknown, Smaller]]),
    ];
    let result = checked(&[vec![0, 1], vec![0, 1]], &calls);
    assert!(result.iter().all(|m| m.levels == [Level::Param(1)]));
}
