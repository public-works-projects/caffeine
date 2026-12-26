//! Which equations join two terms.
use super::*;

impl<L: Copy + Ord> Classes<'_, L> {
    /// The equations that join two terms of one class.
    pub fn explain(&mut self, left: Node, right: Node, out: &mut BTreeSet<L>) {
        self.explain_all(vec![(left, right, self.links.len())], out);
    }

    // Prefer few equations. If the search takes long, the first links do.
    pub(super) fn explain_all(&mut self, pairs: Vec<Pair>, out: &mut BTreeSet<L>) {
        let (mut todo, mut seen, mut short) = (pairs.clone(), BTreeSet::new(), BTreeSet::new());
        let limit = self.work + SHORT;
        while let Some((left, right, before)) = todo.pop() {
            if self.work > limit {
                return self.explain_first(pairs, out);
            }
            if left == right || !seen.insert((left, right, before)) {
                continue;
            }
            for id in self.path(left, right, before) {
                self.reason(id, &mut short, &mut todo);
            }
        }
        out.append(&mut short);
    }

    // [NieuwenhuisOliveras2005] §2.1, lemma 1. The newest union on the way up
    // from both terms to where they meet is part of what joins them. Each
    // one is older than what it explains, so this never goes in a circle.
    pub(super) fn explain_first(&mut self, mut todo: Vec<Pair>, out: &mut BTreeSet<L>) {
        let (mut seen, mut used) = (BTreeSet::new(), BTreeSet::new());
        while let Some((left, right, _)) = todo.pop() {
            self.work += 1;
            if !seen.insert((left, right)) {
                continue;
            }
            if let Some((id, [near, far])) = self.newest(left, right) {
                if used.insert(id) {
                    self.reason(id, out, &mut todo);
                }
                todo.extend([(left, near, id), (far, right, id)]);
            }
        }
    }

    // The newest union between two terms of one class, seen from the left.
    fn newest(&self, left: Node, right: Node) -> Option<(usize, [Node; 2])> {
        let (mut a, mut b) = (left, right);
        let mut newest = None;
        while a != b {
            let (up, over) = (self.unions[a], self.unions[b]);
            let later = |one: &Union, two: Option<Union>| two.is_none_or(|two| one.id < two.id);
            newest = match (up, over) {
                (Some(up), over) if later(&up, over) => {
                    a = up.into;
                    Some((up.id, up.ends))
                }
                (_, Some(over)) => {
                    b = over.into;
                    Some((over.id, [over.ends[1], over.ends[0]]))
                }
                _ => unreachable!("two terms of one class"),
            };
        }
        newest
    }

    /// How far out two terms of one class are joined. The equations came
    /// outermost first, so the newest union is the innermost.
    pub fn joined(&self, left: Node, right: Node) -> Level {
        self.newest(left, right)
            .map_or(0, |(id, _)| self.links[id].level)
    }

    pub(super) fn reason(&self, id: usize, out: &mut BTreeSet<L>, todo: &mut Vec<Pair>) {
        match self.links[id].equation {
            Some(lit) => _ = out.insert(lit),
            None => todo.extend(self.causes(id).into_iter().map(|(a, b)| (a, b, id))),
        }
    }

    // The equal pairs that a link without an equation comes from.
    pub(super) fn causes(&self, id: usize) -> Vec<(Node, Node)> {
        let Link { ends, parts, .. } = self.links[id];
        if let Some(values) = parts {
            return vec![values];
        }
        let [left, right] = ends.map(|end| self.nodes[end].1.iter().copied());
        left.zip(right).collect()
    }

    // The first links say how far out the terms are joined. Take the
    // shortest path of links no deeper than that.
    // Unlike [NieuwenhuisOliveras2005] §3.4, which walks the one path in a
    // forest, links between joined terms are kept and the shortest path is
    // taken. `before` lets a congruence rest on earlier links only, so no
    // explanation is circular.
    // Compare [FlattEtAl2022] §V: it also counts what an argument step costs.
    pub(super) fn path(&mut self, left: Node, right: Node, before: usize) -> Vec<usize> {
        let written = |id: usize| self.links[id].equation.is_some();
        let level = self.joined(left, right);
        let links = &self.links;
        Self::walk(&self.near, (left, right), &mut self.work, written, |id| {
            links[id].before(id, before) && links[id].level <= level
        })
    }

    pub(super) fn walk(
        near: &[Vec<(Node, usize)>],
        (left, right): (Node, Node),
        work: &mut usize,
        written: impl Fn(usize) -> bool,
        open: impl Fn(usize) -> bool,
    ) -> Vec<usize> {
        let mut back = BTreeMap::from([(left, None)]);
        let mut queue = VecDeque::from([left]);
        while let Some(node) = queue.pop_front() {
            if node == right {
                break;
            }
            *work += 1 + near[node].len();
            // Of two links between the same terms, take the equation.
            for equation in [true, false] {
                for &(next, id) in near[node].iter().filter(|l| written(l.1) == equation) {
                    if open(id) && !back.contains_key(&next) {
                        back.insert(next, Some((node, id)));
                        queue.push_back(next);
                    }
                }
            }
        }
        let (mut links, mut at) = (vec![], right);
        while let Some(Some((node, id))) = back.get(&at) {
            links.push(*id);
            at = *node;
        }
        links
    }
}
