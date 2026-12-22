use super::*;
use Level::{Max, Min, Multiset, Param};

fn measure(levels: Vec<Level>) -> Measure {
    Measure { levels, rank: 0 }
}

#[test]
fn lexicographic_descent_allows_reset_only_after_a_strict_step() {
    let a = measure(vec![Param(0), Param(1)]);
    assert!(decreases(
        &a,
        &a,
        &[vec![Smaller, Unknown], vec![Unknown, Unknown]]
    ));
    assert!(decreases(
        &a,
        &a,
        &[vec![Same, Unknown], vec![Unknown, Smaller]]
    ));
    assert!(!decreases(
        &a,
        &a,
        &[vec![Unknown, Unknown], vec![Unknown, Smaller]]
    ));
    let b = Measure {
        rank: 1,
        ..a.clone()
    };
    let equal = [vec![Same, Unknown], vec![Unknown, Same]];
    assert!(decreases(&b, &a, &equal));
    assert!(!decreases(&a, &b, &equal));
}

#[test]
fn max_and_min_require_opposite_cover_directions() {
    let max = measure(vec![Max(vec![0, 1])]);
    let min = measure(vec![Min(vec![0, 1])]);
    let by_one = [vec![Smaller, Unknown], vec![Smaller, Unknown]];
    let of_both = [vec![Smaller, Smaller], vec![Unknown, Unknown]];
    assert!(decreases(&max, &max, &by_one));
    assert!(!decreases(&min, &min, &by_one));
    assert!(!decreases(&max, &max, &of_both));
    assert!(decreases(&min, &min, &of_both));
    assert!(!decreases(&max, &min, &of_both));
}

#[test]
fn multiset_rotation_retains_occurrences_only_once() {
    let m = measure(vec![Multiset(vec![0, 1, 2])]);
    let mut rotation = [
        vec![Unknown, Same, Unknown],
        vec![Unknown, Unknown, Same],
        vec![Smaller, Unknown, Unknown],
    ];
    assert!(decreases(&m, &m, &rotation));
    rotation[2][0] = Same;
    assert!(!decreases(&m, &m, &rotation));
    rotation[2] = vec![Unknown, Same, Unknown];
    assert!(!decreases(&m, &m, &rotation));
    let p = measure(vec![Multiset(vec![0])]);
    assert!(decreases(
        &p,
        &m,
        &[vec![Smaller], vec![Smaller], vec![Smaller]]
    ));
}

#[test]
fn malformed_later_levels_do_not_hide_behind_a_decrease() {
    for bad in [Max(vec![]), Param(5), Multiset(vec![])] {
        let m = measure(vec![Param(0), bad]);
        assert!(!decreases(&m, &m, &[vec![Smaller]]));
    }
}
