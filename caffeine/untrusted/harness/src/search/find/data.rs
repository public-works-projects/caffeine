//! What the finder knows of data types. `v is A` is the equation
//! `v = A(p(v), ..)`, as in the checker, so equal terms carry most of it.
//! What the checker knows by itself, such as that two forms differ, is a
//! fact without a line: a citation names what it rests on.
//! [BarrettEtAl2007] §3.3: Split 1 and Split 2 are the cases of a `match`.
//! The other rules are those of the checker's own closure.
use super::form::{F, Forms, Node, T};
use super::link::Instance;
use caffeine_steps::inspection::{Prefix, Written};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// A form, and its parts with their types.
#[derive(Clone)]
pub(super) struct Form<'a> {
    pub name: &'a str,
    pub parts: Vec<(&'a str, &'a str)>,
}

/// The declarations of the file, as far as terms need them.
#[derive(Default)]
pub(super) struct Data<'a> {
    pub kinds: BTreeMap<&'a str, Vec<Form<'a>>>,
    /// The type of each input and of what each function gives.
    pub sorts: BTreeMap<&'a str, &'a str>,
    /// What no heading may call a part.
    pub taken: BTreeSet<&'a str>,
    /// How many forms stand inside each other in a rule or the goal.
    looks: Cell<usize>,
    /// No terms yet, but the data types for the checker's closure.
    pub empty: Written<'a>,
}

impl<'a> Data<'a> {
    pub fn new(scope: &Prefix<'a>) -> Self {
        let form = |(name, parts): (&'a str, &[_])| Form {
            name,
            parts: parts.to_vec(),
        };
        let kinds = scope.data();
        let kinds = kinds.map(|(kind, forms)| (kind, forms.into_iter().map(form).collect()));
        let results = scope.symbols();
        let results = results.filter_map(|(name, _, output)| Some((name, output?)));
        let inputs = scope.target.params.iter().map(|p| (p.name, p.sort));
        Self {
            kinds: kinds.collect(),
            sorts: results.chain(inputs).collect(),
            taken: scope.names().collect(),
            looks: Cell::new(0),
            empty: scope.written(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    pub fn named(&self, name: &str) -> Option<&Form<'a>> {
        self.kinds.values().flatten().find(|form| form.name == name)
    }
}

impl<'a> Forms<'a> {
    /// The type of a term, where a data type speaks of it.
    fn kind(&self, t: T) -> Option<&'a str> {
        let (name, args) = self.call(t);
        if let Some(&sort) = self.data.sorts.get(name) {
            return Some(sort);
        }
        let of = self.kind(*args.as_deref()?.first()?)?;
        let mut parts = self.data.kinds.get(of)?.iter().flat_map(|form| &form.parts);
        parts.find(|part| part.0 == name).map(|part| part.1)
    }

    /// The forms that a value can have.
    pub fn shapes(&self, t: T) -> &[Form<'a>] {
        let kind = self.kind(t).and_then(|kind| self.data.kinds.get(kind));
        kind.map_or(&[], Vec::as_slice)
    }

    pub fn form_of(&self, t: T) -> Option<&Form<'a>> {
        match self.data.is_empty() {
            true => None,
            false => self.data.named(self.call(t).0),
        }
    }

    pub fn is_form(&self, t: T) -> bool {
        self.form_of(t).is_some()
    }

    /// For `A(x, B(y))` in a rule and a value v: x and y as parts of v.
    pub fn parts_for(&self, rule: F, v: T) -> Vec<Vec<(T, T)>> {
        let mut terms = BTreeSet::new();
        for t in self.atoms(rule).iter().flat_map(|&f| self.operands(f)) {
            self.subterms(t, &mut terms);
        }
        terms.retain(|&t| self.is_form(t));
        let mut found = vec![];
        for t in terms {
            let mut parts = vec![];
            self.read_as(t, v, &mut parts);
            if !parts.is_empty() {
                found.push(parts);
            }
        }
        found
    }

    fn read_as(&self, t: T, v: T, found: &mut Vec<(T, T)>) {
        let form = self.form_of(t).map(|form| form.name);
        let shape = self.shapes(v).iter().find(|shape| Some(shape.name) == form);
        let Some(shape) = shape else {
            return;
        };
        for (&t, &part) in self
            .args(t)
            .iter()
            .zip(self.args(self.whole(v, shape)).iter())
        {
            match self.call(t).1 {
                None => found.push((t, part)),
                Some(_) => self.read_as(t, part, found),
            }
        }
    }

    /// The values that the goal speaks of, and its inputs.
    pub fn values_in(&self, goal: F) -> Vec<T> {
        let mut terms = BTreeSet::new();
        for t in self.atoms(goal).iter().flat_map(|&f| self.operands(f)) {
            self.subterms(t, &mut terms);
        }
        terms.retain(|&t| !self.is_form(t) && !self.shapes(t).is_empty());
        terms.into_iter().collect()
    }

    /// The parts of values that these rules are asked for at.
    pub fn parts_in(&self, rows: &[Rc<Instance>], goal: F) -> Vec<T> {
        let args = rows.iter().flat_map(|row| row.args.iter().copied());
        let limit = self.depth(Some(goal));
        let part = |t: &T| (1..=limit).contains(&self.part_of_part(*t)) && !self.is_form(*t);
        let mut found: Vec<_> = args.filter(part).collect();
        found.sort_by_key(|&t| (self.part_of_part(t), t));
        found.dedup();
        found
    }

    /// Whether v has this type.
    pub fn is_kind(&self, v: T, kind: &str) -> bool {
        self.kind(v) == Some(kind)
    }

    /// `A(p(v), ..)`
    pub fn whole(&self, v: T, form: &Form<'a>) -> T {
        let parts = form.parts.iter();
        let parts = parts.map(|part| self.make(part.0, Some([v].into())));
        self.make(form.name, Some(parts.collect()))
    }

    pub fn is(&self, v: T, form: &Form<'a>) -> F {
        self.equal(v, self.whole(v, form))
    }

    pub fn tests(&self, v: T) -> Vec<F> {
        let shapes = self.shapes(v).iter();
        shapes.map(|form| self.is(v, form)).collect()
    }

    /// The value and the form, if this is `v is A`.
    pub fn test(&self, f: F) -> Option<(T, &Form<'a>)> {
        let (s, t) = self.sides(f)?;
        let of = |v, whole| {
            let form = self.form_of(whole)?;
            (self.form_of(v).is_none() && self.whole(v, form) == whole).then_some((v, form))
        };
        of(s, t).or_else(|| of(t, s))
    }

    /// The term without `p(A(x))`, which is x whatever x is.
    pub fn reduced(&self, t: T) -> T {
        let (name, Some(args)) = self.call(t) else {
            return t;
        };
        let args: Vec<_> = args.iter().map(|&t| self.reduced(t)).collect();
        if let [v] = args[..]
            && let Some(form) = self.form_of(v)
            && let Some(at) = form.parts.iter().position(|part| part.0 == name)
        {
            return self.args(v)[at];
        }
        self.make(name, Some(args.into()))
    }

    /// What a rule says without what the checker knows of forms.
    pub fn reduce(&self, f: F) -> F {
        match self.data.is_empty() {
            true => f,
            false => {
                let atom = |atom| self.about(atom, |t| self.reduced(t));
                self.tidy(self.with(f, &atom))
            }
        }
    }

    /// The term with `v` for `A(p(v), ..)`: what a rule says of v is more
    /// use than what it says of one form of v.
    pub fn gathered(&self, t: T) -> T {
        let (name, Some(args)) = self.call(t) else {
            return t;
        };
        let args: Vec<_> = args.iter().map(|&t| self.gathered(t)).collect();
        let t = self.make(name, Some(args.into()));
        let parts = self.args(t);
        let of = parts
            .first()
            .and_then(|&part| self.args(part).first().copied());
        match (self.form_of(t), of) {
            (Some(form), Some(v)) if self.whole(v, form) == t => v,
            _ => t,
        }
    }

    /// Whether the terms are written in two forms, so that they differ.
    pub fn other_forms(&self, s: T, t: T) -> bool {
        match (self.form_of(s), self.form_of(t)) {
            (Some(a), Some(b)) => a.name != b.name,
            _ => false,
        }
    }

    /// The same atom about other terms.
    fn about(&self, atom: F, term: impl Fn(T) -> T) -> F {
        match self.node(atom) {
            Node::Atom(name, args) => self.atom(name, args.iter().map(|&t| term(t)).collect()),
            Node::Equal(s, t) => self.equal(term(s), term(t)),
            _ => atom,
        }
    }

    /// The same formula with other atoms.
    fn with(&self, f: F, atom: &impl Fn(F) -> F) -> F {
        let each = |fs: &[F]| fs.iter().map(|&f| self.with(f, atom)).collect::<Vec<_>>();
        match self.node(f) {
            Node::True => f,
            Node::Atom(..) | Node::Equal(..) => atom(f),
            Node::Not(f) => self.not(self.with(f, atom)),
            Node::And(fs) => self.all(&each(&fs)),
            Node::Or(fs) => self.any(&each(&fs)),
            Node::Implies(a, b) => self.implies(self.with(a, atom), self.with(b, atom)),
            Node::Iff(a, b) => self.iff(self.with(a, atom), self.with(b, atom)),
        }
    }

    /// Whether the term is `v` where these values have these forms.
    fn fits(&self, t: T, (whole, v): (T, T), known: &[(T, T)]) -> bool {
        let (a, b) = (self.args(t), self.args(whole));
        let part = |(&s, &part): (&T, &T)| {
            let mut forms = known.iter().filter(|(_, v)| *v == part);
            s == part || forms.any(|&form| self.fits(s, form, known))
        };
        t == whole
            || t == v
            || self.call(t).0 == self.call(whole).0 && a.iter().zip(b.iter()).all(part)
    }

    /// `v` for `A(p(v), ..)`, everywhere inside.
    pub fn folded(&self, t: T, known: &[(T, T)]) -> T {
        if self.form_of(t).is_some()
            && let Some(&(_, v)) = known.iter().rfind(|&&form| self.fits(t, form, known))
        {
            return v;
        }
        let t = match self.call(t) {
            (name, Some(args)) if !args.is_empty() => {
                let args = args.iter().map(|&t| self.folded(t, known)).collect();
                self.make(name, Some(args))
            }
            _ => t,
        };
        let whole = known.iter().rfind(|(whole, _)| *whole == t);
        whole.map_or(t, |&(_, v)| v)
    }

    /// The formula where these values have these forms. An atom that is
    /// one of `wanted` there reads as that. `v is A` stays, since `v = v`
    /// says nothing.
    pub fn fold(&self, f: F, known: &[(T, T)], wanted: &[F]) -> F {
        let fits = |s: T, t: T| {
            let mut forms = known.iter().filter(|(_, v)| *v == t);
            s == t || forms.any(|&form| self.fits(s, form, known))
        };
        let atom = |atom: F| {
            let Node::Atom(name, args) = self.node(atom) else {
                return match self.test(atom) {
                    Some(_) => atom,
                    None => self.about(atom, |t| self.folded(t, known)),
                };
            };
            let same = |f: &&F| match self.node(**f) {
                Node::Atom(other, terms) => {
                    other == name
                        && !terms.iter().any(|&t| self.is_form(t))
                        && args.iter().zip(terms.iter()).all(|(&s, &t)| fits(s, t))
                }
                _ => false,
            };
            let found = wanted.iter().find(same).copied();
            found.unwrap_or_else(|| self.about(atom, |t| self.folded(t, known)))
        };
        self.with(f, &atom)
    }

    /// A part in this term that not every value of its type has, with its value.
    pub fn partial(&self, t: T, found: &mut Vec<(T, &'a str)>) {
        let (name, args) = self.call(t);
        let args = args.unwrap_or_else(|| [].into());
        for &arg in args.iter() {
            self.partial(arg, found);
        }
        if let [v] = args[..]
            && !self.data.sorts.contains_key(name)
            && let shapes = self.shapes(v)
            && !shapes.iter().all(|form| form.has(name))
            && !self.form_of(v).is_some_and(|form| form.has(name))
        {
            found.push((v, name));
        }
    }

    /// How many forms stand inside each other in this term.
    fn nested(&self, t: T) -> usize {
        let inner = self.args(t).iter().map(|&t| self.nested(t)).max();
        usize::from(self.is_form(t)) + inner.unwrap_or(0)
    }

    /// How often a part is taken in this term: 2 for `head(tail(t))`.
    pub fn part_of_part(&self, t: T) -> usize {
        let (name, args) = self.call(t);
        let args = args.unwrap_or_else(|| [].into());
        let part = args.len() == 1 && !self.is_form(t) && !self.data.sorts.contains_key(name);
        let inner = args.iter().map(|&t| self.part_of_part(t)).max();
        usize::from(part) + inner.unwrap_or(0)
    }

    /// How far a formula of the file looks into a value.
    pub fn look_into(&self, f: F) {
        let terms = self.atoms(f).into_iter().flat_map(|f| self.operands(f));
        let deep = terms.map(|t| self.nested(t)).max().unwrap_or(0);
        self.data.looks.set(self.data.looks.get().max(deep));
    }

    /// The same from the terms of the goal.
    pub fn depth(&self, goal: Option<F>) -> usize {
        let atoms = goal.map_or(vec![], |goal| self.atoms(goal));
        let terms = atoms.iter().flat_map(|&f| self.operands(f));
        let deep = terms.map(|t| self.part_of_part(t)).max().unwrap_or(0);
        self.data.looks.get().max(1) + deep
    }

    /// The rows without those that Z3 asks for while it goes on into the
    /// parts of parts, or builds larger values, for as long as it likes.
    pub fn near(&self, rows: &[Rc<Instance>], goal: Option<F>) -> Vec<Rc<Instance>> {
        let mut rows = rows.to_vec();
        if !self.data.is_empty() {
            let limit = self.depth(goal);
            let near = |&t: &T| self.part_of_part(t) + self.nested(t) <= limit;
            rows.retain(|row| row.args.iter().all(near));
        }
        rows
    }

    /// The parts of v that have to have a form, for v to be this term.
    pub fn inside(&self, v: T, t: T, found: &mut Vec<T>) {
        let Some(form) = self.form_of(t) else {
            return;
        };
        if !self.shapes(v).iter().any(|shape| shape.name == form.name) {
            return;
        }
        for (&s, &part) in self
            .args(t)
            .iter()
            .zip(self.args(self.whole(v, form)).iter())
        {
            if self.form_of(s).is_some() {
                found.push(part);
                self.inside(part, s, found);
            }
        }
    }

    /// Whether the term may be written wherever its inputs may.
    pub fn sure(&self, t: T) -> bool {
        let mut found = vec![];
        self.partial(t, &mut found);
        found.is_empty()
    }
}

impl Form<'_> {
    pub fn has(&self, name: &str) -> bool {
        self.parts.iter().any(|part| part.0 == name)
    }
}
