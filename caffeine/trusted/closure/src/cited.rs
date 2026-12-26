//! Whether a citation takes part in what joins two terms.
use super::*;

/// Links in order of the path, and the one that carries the mark.
#[derive(Clone)]
pub(super) struct Route {
    links: Vec<usize>,
    marked: usize,
}

// For a marked congruence: the argument and its marked route.
pub(super) type Mark = Option<(usize, Option<Route>)>;

// A citation takes part if its equation lies on a path that repeats no
// term. A walk to the other side of the equation and back does not count.
impl<L: Copy + Ord> Classes<'_, L> {
    pub fn mark(&mut self, cited: impl Fn(L) -> bool) -> bool {
        let cited = |link: &Link<L>| link.equation.is_some_and(&cited);
        let written = |link: &Link<L>| link.equation.map(|_| cited(link).then_some((0, None)));
        self.marks = self.links.iter().map(written).collect();
        self.marks.iter().any(|mark| matches!(mark, Some(Some(_))))
    }

    // A congruence is marked if one of its arguments has a marked route. Find
    // that out when a route needs it. It rests on earlier links only.
    fn marked(&mut self, id: usize) -> bool {
        if self.marks[id].is_none() {
            let found = self.causes(id).into_iter().enumerate();
            let mut found = found.filter_map(|(at, (a, b))| Some((at, self.route(a, b, id)?)));
            let first = found.next();
            self.marks[id] = Some(first.map(|(at, route)| (at, Some(route))));
        }
        matches!(self.marks[id], Some(Some(_)))
    }

    /// The equations of a marked path between two terms, if there is one.
    pub fn explain_marked(&mut self, left: Node, right: Node, out: &mut BTreeSet<L>) -> bool {
        let Some(mut route) = self.route(left, right, self.links.len()) else {
            return false;
        };
        let mut todo = vec![];
        loop {
            for &id in route.links.iter().filter(|&&id| id != route.marked) {
                self.reason(id, out, &mut todo);
            }
            let Some(Some((at, Some(inner)))) = self.marks[route.marked].clone() else {
                self.reason(route.marked, out, &mut todo);
                break;
            };
            let causes = self.causes(route.marked).into_iter().enumerate();
            let others = causes.filter(|(i, _)| *i != at);
            todo.extend(others.map(|(_, (a, b))| (a, b, route.marked)));
            route = inner;
        }
        self.explain_all(todo, out);
        true
    }

    fn route(&mut self, left: Node, right: Node, before: usize) -> Option<Route> {
        if left == right || self.class[left] != self.class[right] {
            return None;
        }
        let mut open: Vec<_> = (0..self.marks.len())
            .filter(|&id| !matches!(self.marks[id], Some(None)))
            .filter(|&id| self.class[self.links[id].ends[0]] == self.class[left])
            .filter(|&id| self.links[id].before(id, before))
            .collect();
        if open.len() > 1 {
            self.on_a_way((left, right), before, &mut open);
        }
        open.into_iter().find_map(|id| {
            if self.spent() {
                return None;
            }
            let marked = self.marked(id);
            marked.then(|| self.through(left, right, id, before))?
        })
    }

    // Keep the links that can lie on a path between two terms that repeats
    // no term, so that `through` need not try the others one by one.
    // [Tarjan1972] §3, Lemma 3 and procedure BICONNECT, which Tarjan credits
    // to Hopcroft and himself: links are in one component if one circle has
    // both. Adapted: a link from the first term to the second closes the
    // circle. A hub may be met twice, so components that share one are one. The
    // paper is about plain graphs: the hubs, and the two ways through them, are
    // a local derivation.
    fn on_a_way(&mut self, (left, right): (Node, Node), before: usize, marked: &mut Vec<usize>) {
        let size = self.nodes.len();
        let mut near = BTreeMap::<usize, Vec<usize>>::new();
        let mut hubs = Groups::default();
        let mut ends = vec![(left, right)];
        for &node in &self.members[self.class[left]] {
            for &(next, id) in self.near[node].iter().filter(|link| link.0 >= node) {
                let link = &self.links[id];
                if link.equation.is_some() {
                    ends.push((node, next));
                } else if id < before {
                    hubs.join(node, next);
                }
            }
        }
        let known: Vec<_> = hubs.above.keys().copied().collect();
        ends.extend(known.into_iter().map(|node| (node, size + hubs.top(node))));
        for (id, &(a, b)) in ends.iter().enumerate() {
            near.entry(a).or_default().push(id);
            near.entry(b).or_default().push(id);
        }
        self.work += 2 * ends.len();
        // The components, each as a group of links.
        let mut parts = Groups::default();
        let mut depth = BTreeMap::from([(left, (0, 0))]);
        let mut walk = vec![(left, usize::MAX, 0)];
        let mut open = vec![];
        while let Some(&mut (node, from, ref mut at)) = walk.last_mut() {
            if let Some(&link) = near[&node].get(*at) {
                *at += 1;
                let (a, b) = ends[link];
                let next = if a == node { b } else { a };
                if link == from || next == node {
                    continue;
                }
                let own = depth[&node].0;
                match depth.get(&next).map(|next| next.0) {
                    None => {
                        depth.insert(next, (walk.len(), walk.len()));
                        open.push(link);
                        walk.push((next, link, 0));
                    }
                    Some(up) if up < own => {
                        open.push(link);
                        let low = &mut depth.get_mut(&node).expect("met").1;
                        *low = up.min(*low);
                    }
                    Some(_) => {}
                }
                continue;
            }
            walk.pop();
            let Some(&(above, ..)) = walk.last() else {
                break;
            };
            let low = depth[&node].1;
            let upper = depth.get_mut(&above).expect("met");
            upper.1 = low.min(upper.1);
            if low >= upper.0 {
                while let Some(link) = open.pop() {
                    parts.join(link, from);
                    if link == from {
                        break;
                    }
                }
            }
        }
        for (hub, links) in near.range(size..) {
            debug_assert!(*hub >= size);
            for &link in links {
                parts.join(link, links[0]);
            }
        }
        let way = parts.top(0);
        let mut fits = BTreeSet::new();
        for (id, &(a, b)) in ends.iter().enumerate().skip(1) {
            if parts.top(id) == way {
                fits.insert((a, b));
            }
        }
        marked.retain(|&id| {
            let [a, b] = self.links[id].ends;
            match self.links[id].equation {
                Some(_) => fits.contains(&(a.min(b), a.max(b))),
                None => fits.contains(&(a, size + hubs.top(a))),
            }
        });
    }

    // Two paths from the ends of the link to the two terms, with no term in
    // common: a flow of two with room for one at each term. Applications
    // that are equal by their arguments meet at one hub, since each is
    // equal to each other one directly.
    // Local derivation: a path through a marked link is two paths without a
    // common term, one from each end. A flow of two finds them. Each link on it
    // is a known equation, so the path is an explanation.
    fn through(&mut self, left: Node, right: Node, marked: usize, before: usize) -> Option<Route> {
        let mut flow = Flow::default();
        let (source, sink) = (3 * self.nodes.len(), 3 * self.nodes.len() + 1);
        let equal =
            |id: usize, link: &Link<L>| id < before && id != marked && link.equation.is_none();
        let mut hubs = BTreeMap::new();
        for &node in &self.members[self.class[left]] {
            flow.arc(2 * node, 2 * node + 1, usize::MAX);
            if hubs.contains_key(&node) {
                continue;
            }
            let mut todo = vec![node];
            while let Some(at) = todo.pop() {
                if hubs.insert(at, node).is_none() {
                    let near = self.near[at].iter();
                    let near = near.filter(|(_, id)| equal(*id, &self.links[*id]));
                    todo.extend(near.map(|(next, _)| *next));
                }
            }
        }
        for (&node, &hub) in &hubs {
            let hub = 2 * self.nodes.len() + hub;
            flow.arc(2 * node + 1, hub, self.links.len() + node);
            flow.arc(hub, 2 * node, self.links.len() + node);
        }
        for (id, link) in self.links.iter().enumerate() {
            let [a, b] = link.ends;
            if link.equation.is_some() && id != marked && self.class[a] == self.class[left] {
                flow.arc(2 * a + 1, 2 * b, id);
                flow.arc(2 * b + 1, 2 * a, id);
            }
        }
        let ends = self.links[marked].ends;
        for (end, target) in ends.into_iter().zip([left, right]) {
            flow.arc(source, 2 * end, usize::MAX);
            flow.arc(2 * target + 1, sink, usize::MAX);
        }
        self.work += 2 * flow.arcs.len();
        if ends[0] == ends[1] || !(flow.augment(source, sink) && flow.augment(source, sink)) {
            return None;
        }
        let (mut links, met): (Vec<_>, Vec<_>) = flow
            .used()
            .into_iter()
            .partition(|&id| id < self.links.len());
        let mut doors = BTreeMap::new();
        for node in met.into_iter().map(|id| id - self.links.len()) {
            let &mut first = doors.entry(hubs[&node]).or_insert(node);
            let open = |id: usize| equal(id, &self.links[id]);
            let path = Self::walk(&self.near, (first, node), &mut self.work, |_| false, open);
            links.extend(path);
        }
        links.push(marked);
        Some(Route { links, marked })
    }
}

// Things that belong together, by one that stands for all.
#[derive(Default)]
struct Groups {
    above: BTreeMap<usize, usize>,
}

impl Groups {
    fn top(&mut self, one: usize) -> usize {
        let mut top = *self.above.entry(one).or_insert(one);
        while self.above[&top] != top {
            top = self.above[&top];
        }
        self.above.insert(one, top);
        top
    }

    fn join(&mut self, one: usize, other: usize) {
        let (one, other) = (self.top(one), self.top(other));
        self.above.insert(one, other);
    }
}

// Unit arcs in pairs, each beside its reverse.
#[derive(Default)]
struct Flow {
    arcs: Vec<(usize, bool, usize)>,
    from: BTreeMap<usize, Vec<usize>>,
}

impl Flow {
    fn arc(&mut self, from: usize, to: usize, link: usize) {
        for (a, b, open) in [(from, to, true), (to, from, false)] {
            self.from.entry(a).or_default().push(self.arcs.len());
            self.arcs.push((b, open, link));
        }
    }

    fn augment(&mut self, source: usize, sink: usize) -> bool {
        let mut back = BTreeMap::from([(source, None)]);
        let mut queue = VecDeque::from([source]);
        while let Some(at) = queue.pop_front() {
            for &arc in self.from.get(&at).into_iter().flatten() {
                let (to, open, _) = self.arcs[arc];
                if open && !back.contains_key(&to) {
                    back.insert(to, Some(arc));
                    queue.push_back(to);
                }
            }
        }
        let mut at = sink;
        while let Some(Some(arc)) = back.get(&at).copied() {
            self.arcs[arc].1 = false;
            self.arcs[arc ^ 1].1 = true;
            at = self.arcs[arc ^ 1].0;
        }
        at == source
    }

    // Links crossed one way only. Both ways would cancel.
    fn used(&self) -> Vec<usize> {
        let mut count = BTreeMap::new();
        for pair in self.arcs.chunks(2).filter(|p| p[0].2 != usize::MAX) {
            if !pair[0].1 {
                *count.entry(pair[0].2).or_insert(0) += 1;
            }
        }
        count
            .into_iter()
            .filter(|(_, n)| *n == 1)
            .map(|(id, _)| id)
            .collect()
    }
}
