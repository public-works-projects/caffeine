//! R-STEPS-11. [NelsonOppen1980] congruence closure over written terms.
//! Equations arrive outermost first, so the tree between two terms uses
//! the outermost ones. [NieuwenhuisOliveras2005] §4: every link keeps its
//! reason, and a congruence rests only on earlier links. Links between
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
    pub fn add(&mut self, term: &crate::syntax::Term<'a>) -> Node {
        let args = term.args.iter().flatten().map(|t| self.add(t)).collect();
        let key = (term.name, args);
        *self.ids.entry(key.clone()).or_insert_with(|| {
            Rc::make_mut(&mut self.nodes).push(key);
            self.nodes.len() - 1
        })
    }
}

// Two terms to explain by links before this one.
type Pair = (Node, Node, usize);

#[derive(Clone)]
struct Link {
    ends: [Node; 2],
    level: Level,
    // None for two applications with equal arguments.
    equation: Option<Lit>,
}

/// Links in order of the path, and the one that carries the mark.
#[derive(Clone)]
struct Route {
    links: Vec<usize>,
    marked: usize,
}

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
    // The links that first joined two groups, then all links.
    tree: Vec<Vec<(Node, usize)>>,
    near: Vec<Vec<(Node, usize)>>,
    // The level of the first link in a class.
    first: Vec<Option<Level>>,
    links: Vec<Link>,
    // For a marked congruence: the argument and its marked route.
    marks: Vec<Option<(usize, Option<Route>)>>,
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
            tree: vec![vec![]; size],
            near: vec![vec![]; size],
            first: vec![None; size],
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
        let level = link.level;
        self.links.push(link);
        self.near[left].push((right, id));
        self.near[right].push((left, id));
        let (mut from, mut into) = (self.class[left], self.class[right]);
        if from == into {
            return;
        }
        self.tree[left].push((right, id));
        self.tree[right].push((left, id));
        if self.members[from].len() > self.members[into].len() {
            std::mem::swap(&mut from, &mut into);
        }
        let firsts = [self.first[from], self.first[into], Some(level)];
        self.first[into] = firsts.into_iter().flatten().min();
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

    /// Whether the other links of a class could settle an equation in it
    /// further out than `level`. The first link is the outermost.
    pub fn may_join(&self, node: Node, level: Level) -> bool {
        self.first[self.class[node]].is_some_and(|first| first < level)
    }

    pub fn class(&self, node: Node) -> usize {
        self.class[node]
    }

    /// The equations that join two terms of one class.
    pub fn explain(&mut self, left: Node, right: Node, out: &mut BTreeSet<Lit>) {
        self.explain_all(vec![(left, right, self.links.len())], out);
    }

    fn explain_all(&mut self, mut todo: Vec<Pair>, out: &mut BTreeSet<Lit>) {
        let mut seen = BTreeSet::new();
        while let Some((left, right, before)) = todo.pop() {
            if left == right || !seen.insert((left, right, before)) {
                continue;
            }
            for id in self.path(left, right, before) {
                self.reason(id, out, &mut todo);
            }
        }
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
    fn path(&mut self, left: Node, right: Node, before: usize) -> Vec<usize> {
        let first = Self::walk(&self.tree, (left, right), &mut self.work, |_| true);
        let level = first.iter().map(|&id| self.links[id].level).max();
        let links = &self.links;
        Self::walk(&self.near, (left, right), &mut self.work, |id| {
            id < before && Some(links[id].level) <= level
        })
    }

    fn walk(
        near: &[Vec<(Node, usize)>],
        (left, right): (Node, Node),
        work: &mut usize,
        open: impl Fn(usize) -> bool,
    ) -> Vec<usize> {
        let mut back = BTreeMap::from([(left, None)]);
        let mut queue = VecDeque::from([left]);
        while let Some(node) = queue.pop_front() {
            if node == right {
                break;
            }
            *work += 1;
            for &(next, id) in &near[node] {
                if open(id) && !back.contains_key(&next) {
                    back.insert(next, Some((node, id)));
                    queue.push_back(next);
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
        self.marks.clear();
        let mut any = false;
        for id in 0..self.links.len() {
            let mark = match self.links[id].equation {
                Some(lit) => cited(lit).then_some((0, None)),
                None if any => {
                    let [left, right] = self.links[id].ends;
                    let args = self.nodes[left].1.iter().zip(&self.nodes[right].1);
                    let args: Vec<_> = args.map(|(&a, &b)| (a, b)).collect();
                    let found = args.into_iter().enumerate();
                    let mut found =
                        found.filter_map(|(at, (a, b))| Some((at, self.route(a, b, id)?)));
                    let first = found.next();
                    first.map(|(at, route)| (at, Some(route)))
                }
                None => None,
            };
            any |= mark.is_some();
            self.marks.push(mark);
        }
        any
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
            let Some((at, Some(inner))) = self.marks[route.marked].clone() else {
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
        (0..before.min(self.marks.len()))
            .filter(|&id| self.marks[id].is_some())
            .filter(|&id| self.class[self.links[id].ends[0]] == self.class[left])
            .collect::<Vec<_>>()
            .into_iter()
            .find_map(|marked| self.through(left, right, marked, before))
    }

    // Two paths from the ends of the link to the two terms, with no term in
    // common: a flow of two with room for one at each term.
    fn through(&mut self, left: Node, right: Node, marked: usize, before: usize) -> Option<Route> {
        let mut flow = Flow::default();
        let (source, sink) = (2 * self.nodes.len(), 2 * self.nodes.len() + 1);
        for &node in &self.members[self.class[left]] {
            flow.arc(2 * node, 2 * node + 1, usize::MAX);
        }
        for (id, link) in self.links[..before].iter().enumerate() {
            let [a, b] = link.ends;
            if id != marked && a != b && self.class[a] == self.class[left] {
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
        let mut links = flow.used();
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
