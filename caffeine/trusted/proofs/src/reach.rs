//! What leads to what, by any number of steps.
use std::collections::{BTreeMap, BTreeSet};

/// All that can be reached from each start of a link. Each link that is
/// followed costs one. None once that is more than the work that is left.
pub fn reached<K: Copy + Ord>(
    links: impl IntoIterator<Item = (K, K)>,
    work: &mut usize,
) -> Option<BTreeMap<K, BTreeSet<K>>> {
    let mut next = BTreeMap::<K, BTreeSet<K>>::new();
    for (from, to) in links {
        next.entry(from).or_default().insert(to);
    }
    let mut all = BTreeMap::new();
    for &from in next.keys() {
        let (mut seen, mut todo) = (BTreeSet::new(), vec![from]);
        while let Some(at) = todo.pop() {
            for &to in next.get(&at).into_iter().flatten() {
                *work = work.checked_sub(1)?;
                if seen.insert(to) {
                    todo.push(to);
                }
            }
        }
        all.insert(from, seen);
    }
    Some(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_start_is_reached_only_by_a_circle() {
        let links = [(1, 2), (2, 3), (3, 2), (4, 1)];
        let mut work = 100;
        let all = reached(links, &mut work).unwrap();
        let of = |from: i32| all[&from].iter().copied().collect::<Vec<_>>();
        assert_eq!((of(1), of(2)), (vec![2, 3], vec![2, 3]));
        assert_eq!((of(3), of(4)), (vec![2, 3], vec![1, 2, 3]));
        // A start on a circle comes up again, so its own link counts twice.
        assert_eq!(100 - work, 3 + 3 + 3 + 4);
    }

    #[test]
    fn it_stops_where_the_work_ends() {
        let all = (0..1000).flat_map(|from| (0..1000).map(move |to| (from, to)));
        let mut work = 5000;
        assert!(reached(all, &mut work).is_none());
        assert_eq!(work, 0);
    }
}
