#![forbid(unsafe_code)]
//! R-STEPS-11. [NelsonOppen1980] congruence closure over written terms.
//! Equations arrive outermost first, so the tree between two terms uses
//! the outermost ones. [NieuwenhuisOliveras2005] §3.4: every link keeps its
//! reason, and a congruence rests on equations and on earlier links. Links between
//! terms already joined are kept, since a citation can name one of them.
mod cited;
pub mod explain;
mod reasons;
mod values;

pub type Level = usize;
use caffeine_language::forms::Forms;
use caffeine_language::types::Symbol;
use cited::Mark;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

pub type Node = usize;

/// An equation that holds from this place inwards.
pub type Equation<L> = (Level, L, Node, Node);

/// Every written term once.
#[derive(Clone, Default)]
pub struct Terms<'a> {
    ids: BTreeMap<(Symbol<'a>, Vec<Node>), Node>,
    pub nodes: Rc<Vec<(Symbol<'a>, Vec<Node>)>>,
}

impl<'a> Terms<'a> {
    pub fn truncate(&mut self, size: usize) {
        if self.nodes.len() > size {
            for key in Rc::make_mut(&mut self.nodes).drain(size..) {
                self.ids.remove(&key);
            }
        }
    }

    pub fn add(&mut self, term: &caffeine_language::syntax::Term<'a>) -> Node {
        let args = term.args.iter().flatten().map(|t| self.add(t)).collect();
        let key = (term.name.clone(), args);
        *self.ids.entry(key.clone()).or_insert_with(|| {
            Rc::make_mut(&mut self.nodes).push(key);
            self.nodes.len() - 1
        })
    }
}

// Two terms to explain by equations and by links before this one.
type Pair = (Node, Node, usize);

#[derive(Clone)]
struct Link<L> {
    ends: [Node; 2],
    level: Level,
    // None for two applications with equal arguments, and for parts.
    equation: Option<L>,
    // Two equal values. The first is written in a form, and the second in the
    // same form or it is the value that a part is taken of.
    parts: Option<(Node, Node)>,
}

// Two terms to join, and why.
type Joined<L> = (Node, Node, Option<L>, Option<(Node, Node)>);

impl<L> Link<L> {
    // An equation stands by itself, so it never explains in a circle.
    fn before(&self, id: usize, bound: usize) -> bool {
        id < bound || self.equation.is_some()
    }
}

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
pub struct Classes<'a, L> {
    // The equations and terms it was made for.
    made_for: Vec<Equation<L>>,
    nodes: Rc<Vec<(Symbol<'a>, Vec<Node>)>>,
    class: Vec<usize>,
    members: Vec<Vec<Node>>,
    // Applications with an argument in this class.
    uses: Vec<Vec<Node>>,
    // [NieuwenhuisOliveras2005] §2.1. The unions as a forest of small depth,
    // each with its link. No path is compressed.
    unions: Vec<Option<Union>>,
    near: Vec<Vec<(Node, usize)>>,
    links: Vec<Link<L>>,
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
    // The classes that grew since circles were looked for.
    grown: Vec<usize>,
    /// Values that would be a part of themselves: the equal pairs on the way.
    pub circles: BTreeSet<Vec<(Node, Node)>>,
    pub work: usize,
    /// Past so much work every answer may be cut short, and none may be used.
    /// Whoever asks sees that by the work.
    pub limit: usize,
}

impl<'a, L: Copy + Ord> Classes<'a, L> {
    /// Whether the answers since then may be cut short.
    pub fn spent(&self) -> bool {
        self.work > self.limit
    }

    pub fn fits(&self, terms: &Terms, equations: &[Equation<L>]) -> bool {
        self.nodes.len() == terms.nodes.len() && self.made_for == equations
    }

    pub fn new(
        terms: &Terms<'a>,
        equations: &[Equation<L>],
        forms: &Forms<'a>,
        limit: usize,
    ) -> Self {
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
            grown: (0..size).collect(),
            circles: BTreeSet::new(),
            work: size,
            limit,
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
        let written = |node: &(Symbol<'a>, Vec<Node>)| {
            let form = forms.form(&node.0)?;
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
            if given.peek().is_none_or(|next| next.0 != level) && classes.may_turn() {
                classes.find_circles();
            }
        }
        classes.hold();
        classes
    }

    fn signature(&self, node: Node) -> (Symbol<'a>, Vec<usize>) {
        let (name, args) = &self.nodes[node];
        (
            name.clone(),
            args.iter().map(|&arg| self.class[arg]).collect(),
        )
    }

    fn link(
        &mut self,
        link: Link<L>,
        signatures: &mut BTreeMap<(Symbol<'a>, Vec<usize>), Node>,
        todo: &mut VecDeque<Joined<L>>,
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
        self.grown.push(into);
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
}

#[cfg(test)]
mod tests;
