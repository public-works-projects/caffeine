//! R-STEPS-11. [NelsonOppen1980] congruence closure over written terms.
//! Equations arrive outermost first, so the tree between two terms uses
//! the outermost ones. [NieuwenhuisOliveras2005] §3.4: every link keeps its
//! reason, and a congruence rests on equations and on earlier links. Links between
//! terms already joined are kept, since a citation can name one of them.
pub mod explain;
use super::letters::Lit;
use super::state::Level;
use crate::forms::Forms;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

pub(super) type Node = usize;

/// An equation that holds from this place inwards.
pub(super) type Equation = (Level, Lit, Node, Node);

/// Every written term once.
#[derive(Clone, Default)]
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
    // None for two applications with equal arguments, and for parts.
    equation: Option<Lit>,
    // Two equal values. The first is written in a form, and the second in the
    // same form or it is the value that a part is taken of.
    parts: Option<(Node, Node)>,
}

// Two terms to join, and why.
type Joined = (Node, Node, Option<Lit>, Option<(Node, Node)>);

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
    // [BarrettEtAl2007] §3.3, rules Decompose, Collapse 1, and Refine with
    // Empty, on the links of this forest instead of by rewriting. A class of
    // equal values remembers one term written in a form. A second one joins
    // their parts, or clashes. Each class has at most one, so every pair is
    // met once.
    forms: Vec<Option<Node>>,
    pub clashes: Vec<(Node, Node)>,
    // Every term written in a form, and those of each class.
    written: Vec<Node>,
    held: BTreeMap<usize, Vec<Node>>,
    /// Values that would be a part of themselves: the equal pairs on the way.
    pub circles: BTreeSet<Vec<(Node, Node)>>,
    pub work: usize,
}

impl<'a> Classes<'a> {
    pub fn fits(&self, terms: &Terms, equations: &[Equation]) -> bool {
        self.nodes.len() == terms.nodes.len() && self.made_for == equations
    }

    pub fn new(terms: &Terms<'a>, equations: &[Equation], forms: &Forms<'a>) -> Self {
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
            forms: vec![None; size],
            clashes: vec![],
            written: vec![],
            held: BTreeMap::new(),
            circles: BTreeSet::new(),
            work: size,
        };
        let mut signatures = BTreeMap::new();
        if !equations.is_empty() || !forms.is_empty() {
            for (node, (_, args)) in terms.nodes.iter().enumerate() {
                for &arg in args {
                    classes.uses[arg].push(node);
                }
                if !args.is_empty() {
                    signatures.insert(classes.signature(node), node);
                }
            }
        }
        let written = |node: &(&'a str, Vec<Node>)| {
            let form = forms.named(node.0)?;
            (form.parts.len() == node.1.len()).then_some(form)
        };
        let mut first = VecDeque::new();
        if !forms.is_empty() {
            for (node, term) in terms.nodes.iter().enumerate() {
                if written(term).is_some() {
                    classes.forms[node] = Some(node);
                    classes.written.push(node);
                    classes.take_parts(node, node, forms, &mut first);
                }
            }
        }
        let given = equations.iter().map(|&(level, lit, left, right)| {
            (level, VecDeque::from([(left, right, Some(lit), None)]))
        });
        let mut given = std::iter::once((0, first)).chain(given).peekable();
        while let Some((level, mut todo)) = given.next() {
            while let Some((left, right, equation, parts)) = todo.pop_front() {
                let link = Link {
                    ends: [left, right],
                    level,
                    equation,
                    parts,
                };
                classes.link(link, &mut signatures, &mut todo, forms);
            }
            // The outermost equations that close a circle are met first.
            if given.peek().is_none_or(|next| next.0 != level) {
                classes.find_circles();
            }
        }
        classes
    }

    /// The term of this class that is written in a form.
    pub fn form(&self, node: Node) -> Option<Node> {
        self.forms[self.class[node]]
    }

    // The parts taken of the values in this class are those of its form.
    fn take_parts(
        &mut self,
        class: usize,
        written: Node,
        forms: &Forms<'a>,
        todo: &mut VecDeque<Joined>,
    ) {
        let (name, args) = &self.nodes[written];
        let form = forms.named(name).expect("a form");
        for &node in &self.uses[class] {
            self.work += 1;
            let (part, of) = &self.nodes[node];
            if let [value] = of.as_slice()
                && let Some(at) = form.parts.iter().position(|known| known.0 == *part)
            {
                todo.push_back((node, args[at], None, Some((written, *value))));
            }
        }
    }

    // Two classes become one. Compare their forms before that.
    fn join_forms(
        &mut self,
        from: usize,
        into: usize,
        forms: &Forms<'a>,
        todo: &mut VecDeque<Joined>,
    ) {
        match (self.forms[from], self.forms[into]) {
            (Some(one), Some(other)) if self.nodes[one].0 == self.nodes[other].0 => {
                let args = self.nodes[one].1.iter().zip(&self.nodes[other].1);
                let same = Some((one, other));
                todo.extend(args.map(|(&a, &b)| (a, b, None, same)));
            }
            (Some(one), Some(other)) => self.clashes.push((one, other)),
            (Some(one), None) => {
                self.take_parts(into, one, forms, todo);
                self.forms[into] = Some(one);
            }
            (None, Some(other)) => self.take_parts(from, other, forms, todo),
            (None, None) => (),
        }
    }

    // [BarrettEtAl2007] §3.3, rule Cycle: no value is a part of itself.
    // Adapted: the walk goes over the terms already here and makes no parts,
    // and the circle becomes a clause of its equations. First drop what no
    // circle can reach. Then look for the shortest circle through each
    // term, so that a cited equation finds its own.
    fn find_circles(&mut self) {
        self.held.clear();
        for &node in &self.written {
            self.held.entry(self.class[node]).or_default().push(node);
        }
        let parts = |held: &BTreeMap<usize, Vec<Node>>, class: usize| -> Vec<usize> {
            let forms = held.get(&class).into_iter().flatten();
            let args = forms.flat_map(|&form| &self.nodes[form].1);
            let args = args.map(|&arg| self.class[arg]);
            args.filter(|class| held.contains_key(class)).collect()
        };
        let mut above = BTreeMap::<usize, usize>::new();
        for &class in self.held.keys() {
            above.entry(class).or_default();
            for part in parts(&self.held, class) {
                *above.entry(part).or_default() += 1;
            }
        }
        let mut free: Vec<_> = above.iter().filter(|c| *c.1 == 0).map(|c| *c.0).collect();
        while let Some(class) = free.pop() {
            above.remove(&class);
            for part in parts(&self.held, class) {
                let left = above.get_mut(&part).expect("not yet dropped");
                *left -= 1;
                if *left == 0 {
                    free.push(part);
                }
            }
        }
        self.work += self.written.len();
        for at in 0..self.written.len() {
            let form = self.written[at];
            if above.contains_key(&self.class[form])
                && let Some(mut circle) = self.way(&[form], form)
            {
                circle.sort_unstable();
                self.circles.insert(circle);
            }
        }
    }

    /// All equal terms that are written in two different forms.
    pub fn clashing(&self) -> Vec<(Node, Node)> {
        let mut pairs = vec![];
        let clashing = self.clashes.iter().map(|pair| self.class[pair.0]);
        for class in clashing.collect::<BTreeSet<_>>() {
            let forms = &self.held[&class];
            for (at, &one) in forms.iter().enumerate() {
                let other = forms[at + 1..].iter();
                let other = other.filter(|&&other| self.nodes[one].0 != self.nodes[other].0);
                pairs.extend(other.map(|&other| (one, other)));
            }
        }
        pairs
    }

    /// The way from a value down to a part of it, as equal pairs, if the
    /// second is a part of the first at some depth.
    pub fn inside(&mut self, whole: Node, part: Node) -> Option<Vec<(Node, Node)>> {
        let forms = self.held.get(&self.class[whole])?.clone();
        let mut way = self.way(&forms, part)?;
        let first = way.pop().expect("a first form");
        way.push((whole, first.1));
        Some(way)
    }

    /// Each step of a circle, from a part of a form to the next form, with the
    /// shortest way round after it.
    /// A citation may join these though the shortest circle does without.
    pub fn round(&mut self) -> Vec<Vec<(Node, Node)>> {
        let mut found = vec![];
        for form in self.written.clone() {
            let args: BTreeSet<_> = self.nodes[form].1.iter().copied().collect();
            for arg in args {
                let next = self.held.get(&self.class[arg]);
                for next in next.cloned().unwrap_or_default() {
                    if next == arg {
                        continue;
                    }
                    if next == form {
                        found.push(vec![(arg, form)]);
                    } else if let Some(mut way) = self.way(&[next], form) {
                        way.retain(|pair| pair.0 != pair.1);
                        way.insert(0, (arg, next));
                        found.push(way);
                    }
                }
            }
        }
        found
    }

    // From one of these forms down to a value. The last pair names the form
    // that the way starts from, equal to itself.
    fn way(&mut self, from: &[Node], goal: Node) -> Option<Vec<(Node, Node)>> {
        let mut steps: Vec<_> = from.iter().map(|&form| (form, form, None)).collect();
        let mut seen = BTreeSet::new();
        let mut at = 0;
        while let Some(&(_, form, _)) = steps.get(at) {
            let nodes = Rc::clone(&self.nodes);
            for &arg in &nodes[form].1 {
                self.work += 1;
                let class = self.class[arg];
                if class == self.class[goal] {
                    let mut way = vec![(arg, goal)];
                    let mut back = Some(at);
                    while let Some(step) = back {
                        let (arg, form, before) = steps[step];
                        way.push((arg, form));
                        back = before;
                    }
                    return Some(way);
                }
                if seen.insert(class) {
                    // A part written in its form needs no equation.
                    let forms = self.held.get(&class).into_iter().flatten();
                    let (own, other): (Vec<_>, Vec<_>) = forms.partition(|&&f| f == arg);
                    let forms = own.into_iter().chain(other);
                    steps.extend(forms.map(|&form| (arg, form, Some(at))));
                }
            }
            at += 1;
        }
        None
    }

    fn signature(&self, node: Node) -> (&'a str, Vec<usize>) {
        let (name, args) = &self.nodes[node];
        (name, args.iter().map(|&arg| self.class[arg]).collect())
    }

    fn link(
        &mut self,
        link: Link,
        signatures: &mut BTreeMap<(&'a str, Vec<usize>), Node>,
        todo: &mut VecDeque<Joined>,
        forms: &Forms<'a>,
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
        self.join_forms(from, into, forms, todo);
        for node in std::mem::take(&mut self.members[from]) {
            self.class[node] = into;
            self.members[into].push(node);
            self.work += 1;
        }
        for node in std::mem::take(&mut self.uses[from]) {
            self.work += 1;
            match signatures.entry(self.signature(node)) {
                std::collections::btree_map::Entry::Occupied(twin) if *twin.get() != node => {
                    todo.push_back((node, *twin.get(), None, None));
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
        match self.links[id].equation {
            Some(lit) => _ = out.insert(lit),
            None => todo.extend(self.causes(id).into_iter().map(|(a, b)| (a, b, id))),
        }
    }

    // The equal pairs that a link without an equation comes from.
    fn causes(&self, id: usize) -> Vec<(Node, Node)> {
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
            let found = self.causes(id).into_iter().enumerate();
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
            let marked = self.marked(id);
            marked.then(|| self.through(left, right, id, before))?
        })
    }

    // Keep the links that can lie on a path between two terms that repeats
    // no term, so that `through` need not try the others one by one.
    // [Tarjan1972] §3, Lemma 3 and procedure BICONNECT, which Tarjan credits
    // to Hopcroft and himself: links are in one component if one circle has
    // both. Adapted: a link from the first term to the second closes the
    // circle. A hub may be met twice, so components that share one are one.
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Term;

    fn term<'a>(terms: &mut Terms<'a>, at: usize, depth: usize) -> Node {
        let names = ["a", "b", "c", "d"];
        let mut term = Term {
            name: names[at % 4],
            args: None,
            short: None,
        };
        for level in 0..depth {
            let other = Term {
                name: names[(at >> level) % 4],
                args: None,
                short: None,
            };
            term = match (at >> (2 + level)) % 2 {
                0 => Term {
                    name: "f",
                    args: Some(vec![term]),
                    short: None,
                },
                _ => Term {
                    name: "g",
                    args: Some(vec![term, other]),
                    short: None,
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
        // In the second half `g(x, y)` is a form and `f(..)` its first part.
        let mut data = Forms::default();
        data.declare("K");
        for (name, parts) in [("g", vec![("f", "K"), ("h", "K")]), ("a", vec![])] {
            data.add(crate::forms::Form {
                name,
                kind: "K",
                parts,
            });
        }
        for round in 0..600 {
            let forms = if round < 300 {
                &Forms::default()
            } else {
                &data
            };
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
            let mut classes = Classes::new(&terms, &equations, forms);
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
                    let again = Classes::new(&terms, &used, forms);
                    // With two forms in one class only the clash counts.
                    let same = again.class(left) == again.class(right);
                    assert!(same || !again.clashes.is_empty());
                }
            }
        }
    }
}
