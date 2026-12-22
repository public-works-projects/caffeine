use super::*;
use Relation::{Same, Smaller, Unknown};

fn call<const N: usize>(caller: usize, callee: usize, rows: [[Relation; N]; N]) -> Call {
    (caller, callee, rows.into_iter().map(Vec::from).collect())
}

fn checked(members: &[Vec<usize>], calls: &[Call]) -> Vec<Measure> {
    let measures = propose(members, calls).expect("a structural certificate");
    for (caller, callee, rows) in calls {
        assert!(decreases(&measures[*caller], &measures[*callee], rows));
    }
    measures
}

#[test]
fn e1_checks_both_ackermann_occurrences_lexicographically() {
    let outer = call(0, 0, [[Smaller, Unknown], [Unknown, Unknown]]);
    let inner = call(0, 0, [[Same, Unknown], [Unknown, Smaller]]);
    let result = checked(&[vec![0, 1]], &[outer, inner]);
    assert_eq!(result[0].levels, [Level::Param(0), Level::Param(1)]);
    assert_eq!(result[0].rank, 0);
}

#[test]
fn e2_swapped_arguments_use_a_multiset() {
    let calls = [call(0, 0, [[Unknown, Same], [Smaller, Unknown]])];
    let result = checked(&[vec![0, 1]], &calls);
    assert_eq!(result[0].levels, [Level::Multiset(vec![0, 1])]);
    assert_eq!(propose(&[vec![1, 0]], &calls), Some(result));
}

#[test]
fn e3_rotation_with_two_distinct_calls_uses_one_multiset() {
    let calls = [
        call(
            0,
            0,
            [
                [Same, Unknown, Unknown],
                [Unknown, Unknown, Smaller],
                [Unknown, Same, Unknown],
            ],
        ),
        call(
            0,
            0,
            [
                [Unknown, Unknown, Same],
                [Unknown, Smaller, Unknown],
                [Same, Unknown, Unknown],
            ],
        ),
    ];
    let result = checked(&[vec![0, 1, 2]], &calls);
    assert_eq!(result[0].levels, [Level::Multiset(vec![0, 1, 2])]);
}

#[test]
fn e4_tagged_max_case_remains_open_with_untagged_collections() {
    let calls = [
        call(
            0,
            0,
            [
                [Unknown, Smaller, Unknown],
                [Unknown, Smaller, Unknown],
                [Unknown, Unknown, Unknown],
            ],
        ),
        call(
            0,
            0,
            [
                [Smaller, Unknown, Unknown],
                [Same, Unknown, Unknown],
                [Unknown, Unknown, Unknown],
            ],
        ),
        call(
            0,
            0,
            [
                [Unknown, Smaller, Unknown],
                [Unknown, Same, Unknown],
                [Unknown, Unknown, Smaller],
            ],
        ),
    ];
    assert!(propose(&[vec![0, 1, 2]], &calls).is_none());
}

#[test]
fn e5_weak_edges_can_use_phase_ranks_after_structural_descent() {
    let calls = [
        call(0, 1, [[Smaller]]),
        call(1, 0, [[Same]]),
        call(1, 0, [[Same]]),
    ];
    let result = checked(&[vec![0], vec![0]], &calls);
    assert_eq!(result[0].levels, [Level::Param(0)]);
    assert_eq!(result[0].levels, result[1].levels);
    assert!(result[0].rank < result[1].rank);
}

#[test]
fn e6_mutual_swap_uses_a_multiset_and_phase_rank() {
    let calls = [
        call(0, 1, [[Unknown, Same], [Smaller, Unknown]]),
        call(1, 0, [[Same, Unknown], [Unknown, Same]]),
    ];
    let result = checked(&[vec![0, 1], vec![0, 1]], &calls);
    assert_eq!(result[0].levels, [Level::Multiset(vec![0, 1])]);
    assert_eq!(result[0].levels, result[1].levels);
    assert!(result[0].rank < result[1].rank);
}

#[test]
fn different_arities_can_use_different_parameter_positions() {
    let into_second = vec![vec![Unknown; 2], vec![Unknown; 2], vec![Smaller, Unknown]];
    let into_first = vec![vec![Unknown, Unknown, Same], vec![Unknown; 3]];
    let calls = [(0, 1, into_second), (1, 0, into_first)];
    let result = checked(&[vec![0], vec![2]], &calls);
    assert_eq!(result[0].levels, [Level::Param(0)]);
    assert_eq!(result[1].levels, [Level::Param(2)]);
    assert!(result[0].rank < result[1].rank);
}

#[test]
fn e7_increase_without_depth_information_is_not_a_weak_edge() {
    let calls = [call(0, 1, [[Smaller]]), call(1, 0, [[Unknown]])];
    assert!(propose(&[vec![0], vec![0]], &calls).is_none());
}

#[test]
fn min_and_max_covers_can_depend_on_different_positions_in_each_call() {
    let max = [
        call(0, 0, [[Smaller, Unknown], [Smaller, Unknown]]),
        call(0, 0, [[Unknown, Smaller], [Unknown, Smaller]]),
    ];
    let min = [
        call(0, 0, [[Smaller, Smaller], [Unknown, Unknown]]),
        call(0, 0, [[Unknown, Unknown], [Smaller, Smaller]]),
    ];
    assert_eq!(
        checked(&[vec![0, 1]], &max)[0].levels,
        [Level::Max(vec![0, 1])]
    );
    assert_eq!(
        checked(&[vec![0, 1]], &min)[0].levels,
        [Level::Min(vec![0, 1])]
    );
}

#[test]
fn strict_edges_do_not_excuse_a_residual_weak_cycle() {
    let calls = [
        call(0, 1, [[Same]]),
        call(1, 0, [[Same]]),
        call(0, 1, [[Smaller]]),
    ];
    assert!(propose(&[vec![0], vec![0]], &calls).is_none());
}

#[test]
fn absent_or_malformed_rows_cannot_manufacture_a_certificate() {
    for (members, calls) in [
        (vec![vec![0]], vec![call(1, 0, [[Same]])]),
        (vec![vec![1]], vec![call(0, 0, [[Smaller]])]),
        (
            vec![vec![0, 1]],
            vec![(0, 0, vec![vec![Smaller, Same], vec![]])],
        ),
    ] {
        assert!(propose(&members, &calls).is_none());
    }
}

#[test]
fn phase_only_measures_cover_an_acyclic_call_graph() {
    let measures = checked(&[vec![], vec![], vec![]], &[(0, 1, vec![]), (1, 2, vec![])]);
    assert!(measures.iter().all(|measure| measure.levels.is_empty()));
    assert_eq!(
        measures
            .iter()
            .map(|measure| measure.rank)
            .collect::<Vec<_>>(),
        [2, 1, 0]
    );
}
