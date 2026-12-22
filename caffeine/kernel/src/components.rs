//! Strongly connected components for source dependency graphs.

/// Return strongly connected components in dependency-first order.
/// An edge points from a node to its dependency, and each component's
/// members are in ascending index order.
///
/// # Panics
///
/// Panics if an edge points outside the node range.
pub fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut transpose = vec![Vec::new(); edges.len()];
    for (node, dependencies) in edges.iter().enumerate() {
        for &dependency in dependencies {
            transpose[dependency].push(node);
        }
    }

    // Kosaraju's two passes. A reverse postorder of the transpose visits
    // dependencies before their callers. Traversing the original graph
    // from each unassigned root then stays within its component.
    let mut membership = vec![usize::MAX; edges.len()];
    let mut groups = Vec::new();
    let mut pending = Vec::new();
    for root in finishing_order(&transpose).into_iter().rev() {
        if membership[root] != usize::MAX {
            continue;
        }
        let index = groups.len();
        membership[root] = index;
        pending.push(root);
        while let Some(node) = pending.pop() {
            for &dependency in &edges[node] {
                if membership[dependency] == usize::MAX {
                    membership[dependency] = index;
                    pending.push(dependency);
                }
            }
        }
        groups.push(Vec::new());
    }
    for (node, index) in membership.into_iter().enumerate() {
        groups[index].push(node);
    }
    groups
}

fn finishing_order(edges: &[Vec<usize>]) -> Vec<usize> {
    let mut visited = vec![false; edges.len()];
    let mut order = Vec::with_capacity(edges.len());
    let mut stack = Vec::new();
    for root in (0..edges.len()).rev() {
        if std::mem::replace(&mut visited[root], true) {
            continue;
        }
        stack.push((root, edges[root].iter()));
        while let Some((node, targets)) = stack.last_mut() {
            if let Some(&target) = targets.next() {
                if !std::mem::replace(&mut visited[target], true) {
                    stack.push((target, edges[target].iter()));
                }
            } else {
                order.push(*node);
                stack.pop();
            }
        }
    }
    order
}

#[cfg(test)]
mod tests {
    use super::components;

    #[test]
    fn each_strong_group_appears_after_its_dependencies() {
        let edges = vec![vec![4], vec![2, 4, 4], vec![1, 0], vec![3], vec![0], vec![]];
        let groups = components(&edges);
        let first = groups.iter().position(|group| group == &[0, 4]).unwrap();
        let second = groups.iter().position(|group| group == &[1, 2]).unwrap();
        assert!(first < second);
        assert!(groups.contains(&vec![3]));
        assert!(groups.contains(&vec![5]));
        assert_eq!(groups.len(), 4);
        assert!(components(&[]).is_empty());
    }

    #[test]
    fn a_long_dependency_chain_uses_an_explicit_stack() {
        let count = 32_768;
        let mut edges: Vec<_> = (1..count).map(|n| vec![n]).collect();
        edges.push(vec![]);
        let groups = components(&edges);
        assert_eq!(groups.len(), count);
        assert!(
            groups
                .iter()
                .zip((0..count).rev())
                .all(|(group, n)| group == &[n])
        );

        edges.last_mut().unwrap().push(0);
        assert_eq!(components(&edges), [(0..count).collect::<Vec<_>>()]);
    }
}
