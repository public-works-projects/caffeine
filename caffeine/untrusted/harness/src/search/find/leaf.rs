//! Open the goal into what is left to show under what is supposed.
use super::Search;
use super::form::{F, Node};
use super::key::Key;
use super::state::State;
use std::collections::VecDeque;

/// One goal left after opening: what to suppose, and what to show then.
pub(super) enum Leaf {
    Goal {
        suppose: Vec<F>,
        goal: F,
    },
    /// `A iff C` from written `iff`s that link A to C.
    Chain {
        goal: F,
        links: Vec<F>,
    },
}

impl Search<'_, '_> {
    /// Open a goal: the parts of an "and" that are implications, the
    /// conditions of an implication, both directions of an "iff".
    pub fn leaves(&self, root: &State, goal: F) -> Vec<Leaf> {
        let mut found = vec![];
        self.open(root, goal, &mut vec![], &mut vec![], &mut found);
        // What is true by form is no work, unless it is all there is.
        let idle = |leaf: &Leaf| match leaf {
            Leaf::Goal { suppose, goal } => {
                let whole = self.forms.implies(self.forms.all(suppose), *goal);
                self.forms.fixed(whole) == Some(true)
            }
            Leaf::Chain { .. } => false,
        };
        if !found.iter().all(idle) {
            found.retain(|leaf| !idle(leaf));
        }
        found
    }

    fn open(
        &self,
        root: &State,
        goal: F,
        above: &mut Vec<F>,
        seen: &mut Vec<Key>,
        found: &mut Vec<Leaf>,
    ) {
        let forms = self.forms;
        let relation = |f| matches!(forms.node(f), Node::Implies(..) | Node::Iff(..));
        match forms.node(goal) {
            Node::And(parts) if parts.iter().any(|&f| relation(f)) => {
                for &part in parts.iter() {
                    self.open(root, part, above, seen, found);
                }
            }
            Node::Implies(a, b) => {
                above.push(a);
                self.open(root, b, above, seen, found);
                above.pop();
            }
            Node::Iff(a, b) if forms.fixed(goal).is_none() => {
                if above.is_empty()
                    && let Some(links) = self.chain(root, goal, a, b)
                {
                    return found.push(Leaf::Chain { goal, links });
                }
                for (a, b) in [(a, b), (b, a)] {
                    above.push(a);
                    self.open(root, b, above, seen, found);
                    above.pop();
                }
            }
            _ => {
                // The same implication in another order is one goal.
                let whole = forms.key(forms.implies(forms.all(above), goal));
                if !seen.contains(&whole) {
                    seen.push(whole);
                    let suppose = above.clone();
                    found.push(Leaf::Goal { suppose, goal });
                }
            }
        }
    }

    fn chain(&self, root: &State, goal: F, a: F, b: F) -> Option<Vec<F>> {
        let key = |f| self.forms.key(f).abs();
        let mut links = vec![];
        for (_, fact) in root.facts.iter() {
            if let Node::Iff(a, b) = self.forms.node(fact.form) {
                links.push((fact.form, key(a), key(b)));
            }
        }
        let mut seen = vec![key(a)];
        let mut open = VecDeque::from([(key(a), vec![])]);
        while let Some((at, path)) = open.pop_front() {
            if at == key(b) {
                let linked = !path.is_empty() && self.forms.follows(&path, goal);
                return linked.then_some(path);
            }
            for &(link, x, y) in &links {
                for (x, y) in [(x, y), (y, x)] {
                    if x == at && !seen.contains(&y) {
                        seen.push(y);
                        open.push_back((y, [path.as_slice(), &[link]].concat()));
                    }
                }
            }
        }
        None
    }
}
