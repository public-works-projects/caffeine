//! Formulas as small numbers. Equal text has an equal number, "and" and
//! "or" are flat, and `false` is the denial of `True`.
use caffeine_view::inspection::{Atom, Formula, Name, Term, Word};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct F(u32);
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct T(u32);

pub(super) const TRUE: F = F(0);
pub(super) const FALSE: F = F(1);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Node<'a> {
    True,
    Atom(&'a str, Rc<[T]>),
    Equal(T, T),
    Not(F),
    And(Rc<[F]>),
    Or(Rc<[F]>),
    Implies(F, F),
    Iff(F, F),
}

/// `args` is none for a parameter, as in `Term`.
type Call<'a> = (&'a str, Option<Rc<[T]>>);

// [FilliatreConchon2006] §1, hash-consing: look a node up before making it,
// so equal text has an equal number. Adapted: numbers in a table for one
// request, not shared pointers. Nothing is ever collected.
struct Table<K> {
    rows: Vec<K>,
    index: BTreeMap<K, u32>,
}

impl<K: Clone + Ord> Table<K> {
    fn new() -> Self {
        Self {
            rows: vec![],
            index: BTreeMap::new(),
        }
    }
    fn number(&mut self, row: K) -> u32 {
        if let Some(&id) = self.index.get(&row) {
            return id;
        }
        let id = self.rows.len() as u32;
        self.rows.push(row.clone());
        self.index.insert(row, id);
        id
    }
}

pub(super) struct Forms<'a> {
    nodes: RefCell<Table<Node<'a>>>,
    terms: RefCell<Table<Call<'a>>>,
    pub(super) keys: super::key::Keys,
    pub(super) data: super::data::Data<'a>,
    pub(super) short: RefCell<Vec<Short>>,
    /// Whether the file says `d is Mon` or `d = Mon`, where it says it first.
    spelt: RefCell<BTreeMap<F, bool>>,
    /// The premises of the goal in its own words: `assume` takes no other.
    premises: RefCell<BTreeMap<super::key::Key, String>>,
}

/// A name for a term, from the heading of a `match`.
#[derive(Clone)]
pub(super) struct Short {
    pub term: T,
    pub name: String,
    pub used: bool,
}

impl<'a> Forms<'a> {
    pub fn new(data: super::data::Data<'a>) -> Self {
        let forms = Self {
            data,
            short: RefCell::default(),
            spelt: RefCell::default(),
            premises: RefCell::default(),
            nodes: RefCell::new(Table::new()),
            terms: RefCell::new(Table::new()),
            keys: Default::default(),
        };
        forms.put(Node::True);
        forms.put(Node::Not(TRUE));
        forms
    }

    fn put(&self, node: Node<'a>) -> F {
        F(self.nodes.borrow_mut().number(node))
    }
    pub fn node(&self, f: F) -> Node<'a> {
        self.nodes.borrow().rows[f.0 as usize].clone()
    }
    pub fn call(&self, t: T) -> Call<'a> {
        self.terms.borrow().rows[t.0 as usize].clone()
    }
    pub fn args(&self, t: T) -> Rc<[T]> {
        self.call(t).1.unwrap_or_else(|| Rc::from([]))
    }

    pub fn term<N: Name<'a>>(&self, t: &Term<'a, N>) -> T {
        let args = t.args.as_ref();
        let args = args.map(|args| args.iter().map(|t| self.term(t)).collect());
        self.make(t.name.text(), args)
    }
    pub fn make(&self, name: &'a str, args: Option<Rc<[T]>>) -> T {
        T(self.terms.borrow_mut().number((name, args)))
    }
    pub fn written(&self, t: T) -> Term<'a, Word<'a>> {
        let (name, args) = self.call(t);
        let args = args.map(|args| args.iter().map(|&t| self.written(t)).collect());
        Term {
            name: name.into(),
            args,
            short: None,
        }
    }

    pub fn read<N: Name<'a>>(&self, f: &Formula<'a, N>) -> F {
        match f {
            Formula::Atomic(atom @ (Atom::Equal(s, t) | Atom::Is(s, t))) => {
                let equal = self.equal(self.term(s), self.term(t));
                let mut spelt = self.spelt.borrow_mut();
                spelt.entry(equal).or_insert(matches!(atom, Atom::Is(..)));
                equal
            }
            Formula::Atomic(Atom::Predicate(t)) => {
                let args = t.args.iter().flatten().map(|t| self.term(t)).collect();
                self.put(Node::Atom(t.name.text(), args))
            }
            Formula::False => FALSE,
            Formula::Not(f) => self.not(self.read(f)),
            Formula::And(fs) => self.all(&fs.iter().map(|f| self.read(f)).collect::<Vec<_>>()),
            Formula::Or(fs) => self.any(&fs.iter().map(|f| self.read(f)).collect::<Vec<_>>()),
            Formula::Implies(a, b) => self.implies(self.read(a), self.read(b)),
            Formula::Iff(a, b) => self.put(Node::Iff(self.read(a), self.read(b))),
        }
    }

    pub fn keep_premises(&self, goal: &Formula<'a>) {
        match goal {
            Formula::Implies(head, tail) => {
                let key = self.key(self.read(head));
                let mut premises = self.premises.borrow_mut();
                premises.entry(key).or_insert_with(|| head.to_string());
                drop(premises);
                self.keep_premises(tail);
            }
            Formula::And(parts) => parts.iter().for_each(|part| self.keep_premises(part)),
            _ => {}
        }
    }

    pub fn show_premise(&self, f: F) -> String {
        let shown = self.show(f);
        let bare = |text: &str| text.replace(['(', ')'], "");
        let known = self.premises.borrow().get(&self.key(f)).cloned();
        // Other parentheses alone make no other premise.
        let known = known.filter(|known| bare(known) != bare(&shown));
        known.unwrap_or(shown)
    }

    fn said_is(&self, f: F) -> bool {
        self.spelt.borrow().get(&f) == Some(&true)
    }

    /// Back to the checker's own formulas, for a query.
    pub fn formula(&self, f: F) -> Formula<'a, Word<'a>> {
        let boxed = |f| Box::new(self.formula(f));
        let list = |fs: Rc<[F]>| fs.iter().map(|&f| self.formula(f)).collect();
        match self.node(f) {
            Node::True => Formula::Not(Box::new(Formula::False)),
            Node::Not(TRUE) => Formula::False,
            Node::Atom(name, args) => {
                let args = args.iter().map(|&t| self.written(t)).collect();
                Formula::Atomic(Atom::Predicate(Term::call(name.into(), args)))
            }
            Node::Equal(s, t) => Formula::Atomic(Atom::Equal(self.written(s), self.written(t))),
            Node::Not(f) => Formula::Not(boxed(f)),
            Node::And(fs) => Formula::And(list(fs)),
            Node::Or(fs) => Formula::Or(list(fs)),
            Node::Implies(a, b) => Formula::Implies(boxed(a), boxed(b)),
            Node::Iff(a, b) => Formula::Iff(boxed(a), boxed(b)),
        }
    }

    pub fn atom(&self, name: &'a str, args: Rc<[T]>) -> F {
        self.put(Node::Atom(name, args))
    }
    pub fn equal(&self, s: T, t: T) -> F {
        self.put(Node::Equal(s, t))
    }
    pub fn not(&self, f: F) -> F {
        self.put(Node::Not(f))
    }
    pub fn implies(&self, a: F, b: F) -> F {
        self.put(Node::Implies(a, b))
    }
    pub fn iff(&self, a: F, b: F) -> F {
        self.put(Node::Iff(a, b))
    }
    pub fn either(&self, f: F) -> F {
        self.any(&[f, self.not(f)])
    }

    /// The conjunction, each part once.
    pub fn all(&self, fs: &[F]) -> F {
        let mut flat = vec![];
        for &f in fs {
            for part in self.parts(f).iter() {
                if !flat.contains(part) {
                    flat.push(*part);
                }
            }
        }
        match flat[..] {
            [] => TRUE,
            [f] => f,
            _ => self.put(Node::And(flat.into())),
        }
    }

    pub fn any(&self, fs: &[F]) -> F {
        let mut flat = vec![];
        for &f in fs {
            match self.node(f) {
                Node::Or(parts) => flat.extend(parts.iter()),
                _ => flat.push(f),
            }
        }
        match flat[..] {
            [] => FALSE,
            [f] => f,
            _ => self.put(Node::Or(flat.into())),
        }
    }

    pub fn parts(&self, f: F) -> Rc<[F]> {
        match self.node(f) {
            Node::And(fs) => fs,
            _ => Rc::from([f]),
        }
    }

    /// The denial as a person would write it.
    pub fn denied(&self, f: F) -> F {
        let each = |fs: &[F]| fs.iter().map(|&f| self.denied(f)).collect::<Vec<_>>();
        match self.node(f) {
            Node::Not(f) => f,
            Node::Or(fs) => self.all(&each(&fs)),
            Node::And(fs) if fs.iter().any(|&f| matches!(self.node(f), Node::Not(_))) => {
                self.any(&each(&fs))
            }
            Node::Implies(a, b) => self.all(&[a, self.denied(b)]),
            _ => self.not(f),
        }
    }

    /// The formula with an outer denial moved one step in, where that
    /// says more plainly what it gives.
    pub fn plain(&self, f: F) -> F {
        let Node::Not(inner) = self.node(f) else {
            return f;
        };
        match self.node(inner) {
            Node::Or(_) | Node::Implies(..) | Node::Not(_) => self.denied(inner),
            Node::Iff(a, b) => self.iff(a, self.denied(b)),
            _ => f,
        }
    }

    /// `A implies (B implies C)` as the conditions A, B and the result C.
    pub fn conditions(&self, mut f: F) -> (Vec<F>, F) {
        let mut heads = vec![];
        while let Node::Implies(a, b) = self.node(f) {
            heads.extend(self.parts(a).iter());
            f = b;
        }
        (heads, f)
    }

    /// The same without the parts that are true or false by form, and with
    /// each side once. The checker takes both for one formula.
    pub fn tidy(&self, f: F) -> F {
        if let Some(value) = self.fixed(f) {
            return if value { TRUE } else { FALSE };
        }
        let each = |fs: &[F]| {
            let mut kept: Vec<F> = vec![];
            for f in fs.iter().map(|&f| self.tidy(f)) {
                if !kept.iter().any(|&g| self.same(f, g)) {
                    kept.push(f);
                }
            }
            kept
        };
        let without = |fs: Vec<F>, idle| fs.into_iter().filter(|&f| f != idle).collect::<Vec<_>>();
        match self.node(f) {
            Node::True | Node::Atom(..) | Node::Equal(..) => f,
            Node::Not(f) => self.not(self.tidy(f)),
            Node::And(fs) => self.all(&without(each(&fs), TRUE)),
            Node::Or(fs) => {
                // `A` goes from `A or (not B implies A)`.
                let mut kept = without(each(&fs), FALSE);
                let mut i = 0;
                while i < kept.len() {
                    let more = |g: F| g != kept[i] && self.same(self.any(&[kept[i], g]), g);
                    match kept.iter().any(|&g| more(g)) {
                        true => drop(kept.remove(i)),
                        false => i += 1,
                    }
                }
                self.any(&kept)
            }
            Node::Implies(a, b) => {
                let (head, tail) = (self.tidy(a), self.tidy(b));
                match self.node(tail) {
                    // `B implies not (B and C)` says its tail.
                    _ if self.key(f) == self.key(tail) => tail,
                    Node::Not(TRUE) if b != FALSE => self.denied(head),
                    _ => self.implies(head, tail),
                }
            }
            Node::Iff(a, b) => match (self.tidy(a), self.tidy(b)) {
                (TRUE, f) | (f, TRUE) => f,
                (FALSE, f) | (f, FALSE) => self.denied(f),
                (a, b) => self.iff(a, b),
            },
        }
    }

    fn below(&self, f: F) -> Vec<F> {
        match self.node(f) {
            Node::True | Node::Atom(..) | Node::Equal(..) => vec![],
            Node::Not(f) => vec![f],
            Node::And(fs) | Node::Or(fs) => fs.to_vec(),
            Node::Implies(a, b) | Node::Iff(a, b) => vec![a, b],
        }
    }

    /// The formula and everything inside it, outermost first.
    pub fn within(&self, f: F) -> Vec<F> {
        let mut all = vec![f];
        for part in self.below(f) {
            all.extend(self.within(part));
        }
        all
    }

    pub fn atoms(&self, f: F) -> Vec<F> {
        let mut atoms = vec![];
        for g in self.within(f) {
            if self.is_atom(g) && !atoms.contains(&g) {
                atoms.push(g);
            }
        }
        atoms
    }

    pub fn is_atom(&self, f: F) -> bool {
        matches!(self.node(f), Node::Atom(..) | Node::Equal(..))
    }
    pub fn sides(&self, f: F) -> Option<(T, T)> {
        match self.node(f) {
            Node::Equal(s, t) => Some((s, t)),
            _ => None,
        }
    }
    /// The direct subterms of an atom.
    pub fn operands(&self, f: F) -> Vec<T> {
        match self.node(f) {
            Node::Atom(_, args) => args.to_vec(),
            Node::Equal(s, t) => vec![s, t],
            _ => vec![],
        }
    }

    pub fn subterms(&self, t: T, all: &mut std::collections::BTreeSet<T>) {
        if all.insert(t) {
            for &arg in self.args(t).iter() {
                self.subterms(arg, all);
            }
        }
    }

    pub fn substitute(&self, t: T, map: &BTreeMap<&'a str, T>) -> T {
        match self.call(t) {
            (name, None) => map.get(name).copied().unwrap_or(t),
            (name, Some(args)) => {
                let args = args.iter().map(|&t| self.substitute(t, map)).collect();
                self.make(name, Some(args))
            }
        }
    }

    pub fn instance(&self, f: F, map: &BTreeMap<&'a str, T>) -> F {
        let each = |fs: Rc<[F]>| {
            fs.iter()
                .map(|&f| self.instance(f, map))
                .collect::<Vec<_>>()
        };
        let term = |t| self.substitute(t, map);
        match self.node(f) {
            Node::True => TRUE,
            Node::Atom(name, args) => {
                self.put(Node::Atom(name, args.iter().map(|&t| term(t)).collect()))
            }
            Node::Equal(s, t) => self.equal(term(s), term(t)),
            Node::Not(f) => self.not(self.instance(f, map)),
            Node::And(fs) => self.all(&each(fs)),
            Node::Or(fs) => self.any(&each(fs)),
            Node::Implies(a, b) => self.implies(self.instance(a, map), self.instance(b, map)),
            Node::Iff(a, b) => self.iff(self.instance(a, map), self.instance(b, map)),
        }
    }

    pub fn show_term(&self, t: T) -> String {
        let mut short = self.short.borrow_mut();
        if let Some(known) = short.iter_mut().find(|known| known.term == t) {
            known.used = true;
            return known.name.clone();
        }
        drop(short);
        self.show_call(self.call(t).0, &self.args(t))
    }

    pub fn shorten(&self, term: T, name: String) {
        let used = false;
        self.short.borrow_mut().push(Short { term, name, used });
    }

    /// Whether a heading may give this name.
    pub fn is_free(&self, name: &str) -> bool {
        let short = self.short.borrow();
        !self.data.taken.contains(name) && !short.iter().any(|known| known.name == name)
    }

    pub fn show_call(&self, name: &str, args: &[T]) -> String {
        if args.is_empty() {
            return name.into();
        }
        let args: Vec<_> = args.iter().map(|&t| self.show_term(t)).collect();
        format!("{name}({})", args.join(", "))
    }

    /// Every compound inside another has its own parentheses.
    pub fn show(&self, f: F) -> String {
        let join = |fs: &[F], word: &str| {
            let parts = fs.iter().map(|&f| match self.node(f) {
                Node::And(_) | Node::Or(_) | Node::Implies(..) | Node::Iff(..) => {
                    format!("({})", self.show(f))
                }
                _ => self.show(f),
            });
            parts.collect::<Vec<_>>().join(word)
        };
        match self.node(f) {
            Node::True => "not false".into(),
            Node::Not(TRUE) => "false".into(),
            Node::Atom(name, args) => self.show_call(name, &args),
            Node::Equal(s, t) => match self.test(f) {
                Some((v, form)) if !form.parts.is_empty() || self.said_is(f) => {
                    format!("{} is {}", self.show_term(v), form.name)
                }
                _ => format!("{} = {}", self.show_term(s), self.show_term(t)),
            },
            Node::Not(f) => format!("not {}", join(&[f], "")),
            Node::And(fs) => join(&fs, " and "),
            Node::Or(fs) => join(&fs, " or "),
            Node::Implies(a, b) => join(&[a, b], " implies "),
            Node::Iff(a, b) => join(&[a, b], " iff "),
        }
    }
}
