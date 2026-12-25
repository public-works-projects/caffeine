//! R-STEPS-11. [NelsonOppen1980] congruence closure over written terms.
//! Equations arrive outermost first, so the tree between two terms uses
//! the outermost ones. [NieuwenhuisOliveras2005] §3.4: every link keeps its
//! reason, and a congruence rests on equations and on earlier links. Links between
//! terms already joined are kept, since a citation can name one of them.
use super::letters::Lit;
use super::state::Level;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

pub(super) type Node = usize;

/// An equation that holds from this place inwards.
pub(super) type Equation = (Level, Lit, Node, Node);

/// Every written term once.
#[derive(Default)]
pub(super) struct Terms<'a> {
    ids: BTreeMap<(&'a str, Vec<Node>), Node>,
    pub nodes: Rc<Vec<(&'a str, Vec<Node>)>>,
}

impl<'a> Terms<'a> {
    pub fn truncate(&mut self, size: usize) {
        if self.nodes.len() > size {
            for key in Rc::make_mut(&mut self.nodes).drain(size..) {
                self.ids.remove(&key);
            }
        }
    }

    pub fn add(&mut self, term: &crate::syntax::Term<'a>) -> Node {
        let args = term.args.iter().flatten().map(|t| self.add(t)).collect();
        let key = (term.name, args);
        *self.ids.entry(key.clone()).or_insert_with(|| {
            Rc::make_mut(&mut self.nodes).push(key);
            self.nodes.len() - 1
        })
    }
}

// Two terms to explain by equations and by links before this one.
type Pair = (Node, Node, usize);

#[derive(Clone)]
struct Link {
    ends: [Node; 2],
    level: Level,
    // None for two applications with equal arguments.
    equation: Option<Lit>,
}

impl Link {
    // An equation stands by itself, so it never explains in a circle.
    fn before(&self, id: usize, bound: usize) -> bool {
        id < bound || self.equation.is_some()
    }
}

/// Links in order of the path, and the one that carries the mark.
#[derive(Clone)]
struct Route {
    links: Vec<usize>,
    marked: usize,
}

// For a marked congruence: the argument and its marked route.
type Mark = Option<(usize, Option<Route>)>;

/// One class went into another by a link, with its ends in that order.
#[derive(Clone, Copy)]
struct Union {
    into: usize,
    id: usize,
    ends: [Node; 2],
}

// How many steps the search for a short explanation may take.
const SHORT: usize = 1024;

/// Kept while the same equations hold.
#[derive(Clone, Default)]
pub(super) struct Classes<'a> {
    // The equations and terms it was made for.
    made_for: Vec<Equation>,
    nodes: Rc<Vec<(&'a str, Vec<Node>)>>,
    class: Vec<usize>,
    members: Vec<Vec<Node>>,
    // Applications with an argument in this class.
    uses: Vec<Vec<Node>>,
    // [NieuwenhuisOliveras2005] §2.1. The unions as a forest of small depth,
    // each with its link. No path is compressed.
    unions: Vec<Option<Union>>,
    near: Vec<Vec<(Node, usize)>>,
    links: Vec<Link>,
    // None: not asked yet.
    marks: Vec<Option<Mark>>,
    pub work: usize,
}

impl<'a> Classes<'a> {
    pub fn fits(&self, terms: &Terms, equations: &[Equation]) -> bool {
        self.nodes.len() == terms.nodes.len() && self.made_for == equations
    }

    pub fn new(terms: &Terms<'a>, equations: &[Equation]) -> Self {
        let size = terms.nodes.len();
        let mut classes = Self {
            made_for: equations.to_vec(),
            nodes: Rc::clone(&terms.nodes),
            class: (0..size).collect(),
            members: (0..size).map(|n| vec![n]).collect(),
            uses: vec![vec![]; size],
            unions: vec![None; size],
            near: vec![vec![]; size],
            links: vec![],
            marks: vec![],
            work: size,
        };
        let mut signatures = BTreeMap::new();
        if !equations.is_empty() {
            for (node, (_, args)) in terms.nodes.iter().enumerate() {
                for &arg in args {
                    classes.uses[arg].push(node);
                }
                if !args.is_empty() {
                    signatures.insert(classes.signature(node), node);
                }
            }
        }
        for &(level, lit, left, right) in equations {
            let mut todo = VecDeque::from([(left, right, Some(lit))]);
            while let Some((left, right, equation)) = todo.pop_front() {
                let link = Link {
                    ends: [left, right],
                    level,
                    equation,
                };
                classes.link(link, &mut signatures, &mut todo);
            }
        }
        classes
    }

    fn signature(&self, node: Node) -> (&'a str, Vec<usize>) {
        let (name, args) = &self.nodes[node];
        (name, args.iter().map(|&arg| self.class[arg]).collect())
    }

    fn link(
        &mut self,
        link: Link,
        signatures: &mut BTreeMap<(&'a str, Vec<usize>), Node>,
        todo: &mut VecDeque<(Node, Node, Option<Lit>)>,
    ) {
        self.work += 1;
        let id = self.links.len();
        let [left, right] = link.ends;
        self.links.push(link);
        self.near[left].push((right, id));
        self.near[right].push((left, id));
        let (mut from, mut into) = (self.class[left], self.class[right]);
        if from == into {
            return;
        }
        let mut ends = [left, right];
        if self.members[from].len() > self.members[into].len() {
            std::mem::swap(&mut from, &mut into);
            ends.reverse();
        }
        self.unions[from] = Some(Union { into, id, ends });
        for node in std::mem::take(&mut self.members[from]) {
            self.class[node] = into;
            self.members[into].push(node);
            self.work += 1;
        }
        for node in std::mem::take(&mut self.uses[from]) {
            self.work += 1;
            match signatures.entry(self.signature(node)) {
                std::collections::btree_map::Entry::Occupied(twin) if *twin.get() != node => {
                    todo.push_back((node, *twin.get(), None));
                }
                entry => _ = entry.or_insert(node),
            }
            self.uses[into].push(node);
        }
    }

    pub fn class(&self, node: Node) -> usize {
        self.class[node]
    }

    /// The equations that join two terms of one class.
    pub fn explain(&mut self, left: Node, right: Node, out: &mut BTreeSet<Lit>) {
        self.explain_all(vec![(left, right, self.links.len())], out);
    }

    // Prefer few equations. If the search takes long, the first links do.
    fn explain_all(&mut self, pairs: Vec<Pair>, out: &mut BTreeSet<Lit>) {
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
    fn explain_first(&mut self, mut todo: Vec<Pair>, out: &mut BTreeSet<Lit>) {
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

    fn reason(&self, id: usize, out: &mut BTreeSet<Lit>, todo: &mut Vec<Pair>) {
        let [left, right] = self.links[id].ends;
        match self.links[id].equation {
            Some(lit) => _ = out.insert(lit),
            None => {
                let args = self.nodes[left].1.iter().zip(&self.nodes[right].1);
                todo.extend(args.map(|(&a, &b)| (a, b, id)));
            }
        }
    }

    // The first links say how far out the terms are joined. Take the
    // shortest path of links no deeper than that.
    // Unlike [NieuwenhuisOliveras2005] §3.4, which walks the one path in a
    // forest, links between joined terms are kept and the shortest path is
    // taken. `before` lets a congruence rest on earlier links only, so no
    // explanation is circular.
    fn path(&mut self, left: Node, right: Node, before: usize) -> Vec<usize> {
        let written = |id: usize| self.links[id].equation.is_some();
        let level = self.joined(left, right);
        let links = &self.links;
        Self::walk(&self.near, (left, right), &mut self.work, written, |id| {
            links[id].before(id, before) && links[id].level <= level
        })
    }

    fn walk(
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

// A citation takes part if its equation lies on a path that repeats no
// term. A walk to the other side of the equation and back does not count.
impl Classes<'_> {
    pub fn mark(&mut self, cited: impl Fn(Lit) -> bool) -> bool {
        let cited = |link: &Link| link.equation.is_some_and(&cited);
        let written = |link: &Link| link.equation.map(|_| cited(link).then_some((0, None)));
        self.marks = self.links.iter().map(written).collect();
        self.marks.iter().any(|mark| matches!(mark, Some(Some(_))))
    }

    // A congruence is marked if one of its arguments has a marked route. Find
    // that out when a route needs it. It rests on earlier links only.
    fn marked(&mut self, id: usize) -> bool {
        if self.marks[id].is_none() {
            let [left, right] = self.links[id].ends;
            let args = self.nodes[left].1.iter().zip(&self.nodes[right].1);
            let args: Vec<_> = args.map(|(&a, &b)| (a, b)).collect();
            let found = args.into_iter().enumerate();
            let mut found = found.filter_map(|(at, (a, b))| Some((at, self.route(a, b, id)?)));
            let first = found.next();
            self.marks[id] = Some(first.map(|(at, route)| (at, Some(route))));
        }
        matches!(self.marks[id], Some(Some(_)))
    }

    /// The equations of a marked path between two terms, if there is one.
    pub fn explain_marked(&mut self, left: Node, right: Node, out: &mut BTreeSet<Lit>) -> bool {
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
            let [left, right] = self.links[route.marked].ends;
            let args = self.nodes[left].1.iter().zip(&self.nodes[right].1);
            let others = args.enumerate().filter(|(i, _)| *i != at);
            todo.extend(others.map(|(_, (&a, &b))| (a, b, route.marked)));
            route = inner;
        }
        self.explain_all(todo, out);
        true
    }

    fn route(&mut self, left: Node, right: Node, before: usize) -> Option<Route> {
        if left == right || self.class[left] != self.class[right] {
            return None;
        }
        (0..self.marks.len()).find_map(|id| {
            let here = self.class[self.links[id].ends[0]] == self.class[left];
            if !here || !self.links[id].before(id, before) || !self.marked(id) {
                return None;
            }
            self.through(left, right, id, before)
        })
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
        let equal = |id: usize, link: &Link| id < before && id != marked && link.equation.is_none();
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Term;

    fn term<'a>(terms: &mut Terms<'a>, at: usize, depth: usize) -> Node {
        let names = ["a", "b", "c", "d"];
        let mut term = Term {
            name: names[at % 4],
            args: None,
        };
        for level in 0..depth {
            let other = Term {
                name: names[(at >> level) % 4],
                args: None,
            };
            term = match (at >> (2 + level)) % 2 {
                0 => Term {
                    name: "f",
                    args: Some(vec![term]),
                },
                _ => Term {
                    name: "g",
                    args: Some(vec![term, other]),
                },
            };
        }
        terms.add(&term)
    }

    // Both ways of explaining give equations that join the two terms, and
    // none from further in than `joined` says.
    #[test]
    fn an_explanation_is_enough() {
        let mut seed = 7_usize;
        let mut next = move |n: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        for _ in 0..300 {
            let mut terms = Terms::default();
            let nodes: Vec<_> = (0..14)
                .map(|_| term(&mut terms, next(256), next(4)))
                .collect();
            let mut equations: Vec<_> = (0..9)
                .map(|i| {
                    (
                        next(3),
                        Lit::at(2 * i + 2),
                        nodes[next(14)],
                        nodes[next(14)],
                    )
                })
                .collect();
            equations.sort_unstable();
            let mut classes = Classes::new(&terms, &equations);
            for (&left, &right) in nodes.iter().flat_map(|a| nodes.iter().map(move |b| (a, b))) {
                if classes.class(left) != classes.class(right) {
                    continue;
                }
                let (mut short, mut first) = (BTreeSet::new(), BTreeSet::new());
                classes.explain(left, right, &mut short);
                classes.explain_first(vec![(left, right, 0)], &mut first);
                for found in [short, first] {
                    let used = equations.iter().filter(|one| found.contains(&one.1));
                    let used: Vec<_> = used.copied().collect();
                    let level = used.iter().map(|one| one.0).max().unwrap_or(0);
                    assert!(level <= classes.joined(left, right));
                    let again = Classes::new(&terms, &used);
                    assert_eq!(again.class(left), again.class(right));
                }
            }
        }
    }
}
