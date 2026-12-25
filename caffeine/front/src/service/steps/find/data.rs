//! What the finder knows of data types. `v is A` is the equation
//! `v = A(p(v), ..)`, as in the checker, so equal terms carry most of it.
//! What the checker knows by itself, such as that two forms differ, is a
//! fact without a line: a citation names what it rests on.
//! [BarrettEtAl2007] §3.3: Split 1 and Split 2 are the cases of a `match`.
//! The other rules are those of the checker's own closure.
use super::form::{F, Forms, Node, T};
use super::key::Key;
use super::link::Instance;
use super::plan::{Shape, Split};
use super::state::{Fact, How, State};
use super::{Search, Stop};
use caffeine_steps::inspection::{Prefix, Written};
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
    kinds: BTreeMap<&'a str, Vec<Form<'a>>>,
    /// The type of each input and of what each function gives.
    sorts: BTreeMap<&'a str, &'a str>,
    /// What no heading may call a part.
    pub taken: BTreeSet<&'a str>,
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
            empty: scope.written(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    fn named(&self, name: &str) -> Option<&Form<'a>> {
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

    fn form_of(&self, t: T) -> Option<&Form<'a>> {
        match self.data.is_empty() {
            true => None,
            false => self.data.named(self.call(t).0),
        }
    }

    /// `A(p(v), ..)`
    fn whole(&self, v: T, form: &Form<'a>) -> T {
        let parts = form.parts.iter();
        let parts = parts.map(|part| self.make(part.0, Some([v].into())));
        self.make(form.name, Some(parts.collect()))
    }

    fn is(&self, v: T, form: &Form<'a>) -> F {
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

    pub fn reduce(&self, f: F) -> F {
        match self.data.is_empty() {
            true => f,
            false => self.with(f, &|t| self.reduced(t)),
        }
    }

    /// The same formula with other terms.
    fn with(&self, f: F, term: &impl Fn(T) -> T) -> F {
        let each = |fs: &[F]| fs.iter().map(|&f| self.with(f, term)).collect::<Vec<_>>();
        match self.node(f) {
            Node::True => f,
            Node::Atom(name, args) => self.atom(name, args.iter().map(|&t| term(t)).collect()),
            Node::Equal(s, t) => self.equal(term(s), term(t)),
            Node::Not(f) => self.not(self.with(f, term)),
            Node::And(fs) => self.all(&each(&fs)),
            Node::Or(fs) => self.any(&each(&fs)),
            Node::Implies(a, b) => self.implies(self.with(a, term), self.with(b, term)),
            Node::Iff(a, b) => self.iff(self.with(a, term), self.with(b, term)),
        }
    }

    /// `v` for `A(p(v), ..)`, everywhere inside.
    fn folded(&self, t: T, known: &[(T, T)]) -> T {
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

    /// Any equation stays, since `v = v` says nothing.
    fn fold(&self, f: F, known: &[(T, T)]) -> F {
        let equal = self.atoms(f).iter().any(|&atom| self.test(atom).is_some());
        match equal {
            true => f,
            false => self.with(f, &|t| self.folded(t, known)),
        }
    }

    /// A part in this term that not every value of its type has, with its value.
    fn partial(&self, t: T, found: &mut Vec<(T, &'a str)>) {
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

    /// Whether the term may be written wherever its inputs may.
    pub fn sure(&self, t: T) -> bool {
        let mut found = vec![];
        self.partial(t, &mut found);
        found.is_empty()
    }
}

impl Form<'_> {
    fn has(&self, name: &str) -> bool {
        self.parts.iter().any(|part| part.0 == name)
    }
}

impl<'a> Search<'_, 'a> {
    /// Collect the values that have forms, and all that is said of them.
    pub(super) fn values_of(&mut self, said: &[F]) {
        let forms = self.forms;
        if forms.data.is_empty() {
            return;
        }
        let mut terms = BTreeSet::new();
        for t in said.iter().flat_map(|&f| forms.operands(f)) {
            forms.subterms(t, &mut terms);
        }
        for args in self.rows.iter().flat_map(|row| &row.args) {
            forms.subterms(*args, &mut terms);
        }
        let has_forms = |&t: &T| !forms.shapes(t).is_empty() && forms.form_of(t).is_none();
        self.values = terms.iter().copied().filter(has_forms).collect();
        let mut known = vec![];
        for &v in &self.values {
            for form in forms.shapes(v) {
                known.push((forms.whole(v, form), v));
                forms.subterms(forms.whole(v, form), &mut self.terms);
            }
        }
        // As the rules read inside the cases.
        let (plain, bare): (Vec<_>, Vec<_>) = known
            .into_iter()
            .partition(|(whole, _)| !forms.args(*whole).is_empty());
        let mut lists = vec![plain.clone()];
        lists.extend(
            bare.into_iter()
                .map(|one| [plain.as_slice(), &[one]].concat()),
        );
        for row in &self.rows {
            for list in &lists {
                let form = forms.tidy(forms.fold(row.form, list));
                for f in forms.within(form) {
                    if form != f && forms.fixed(f).is_none() && !self.wanted.contains(&f) {
                        self.wanted.push(f);
                    }
                }
                for t in forms.atoms(form).iter().flat_map(|&f| forms.operands(f)) {
                    forms.subterms(t, &mut self.terms);
                }
            }
        }
    }

    /// Whether every part in this term is there.
    fn there(&self, state: &State, t: T) -> bool {
        let mut parts = vec![];
        self.forms.partial(t, &mut parts);
        parts.iter().all(|&(v, name)| {
            let shapes = self.forms.shapes(v).iter();
            let mut has = shapes.filter(|form| form.has(name));
            has.any(|form| {
                let key = self.forms.key(self.forms.is(v, form));
                state.facts.has(key)
            })
        })
    }

    /// A fact or a case may only be about parts that are there.
    pub(super) fn speaks(&self, state: &State, f: F) -> bool {
        self.values.is_empty()
            || self.forms.atoms(f).iter().all(|&atom| {
                let test = self.forms.test(atom).map(|(v, _)| vec![v]);
                let terms = test.unwrap_or_else(|| self.forms.operands(atom));
                terms.iter().all(|&t| self.there(state, t))
            })
    }

    fn silent(&self, state: &mut State, form: F, from: Vec<Key>) -> bool {
        let cost = state.cost(&from);
        self.add(state, Fact::new(form, How::Data, None, from, cost))
    }

    /// Settle which forms the values have, as far as the facts do.
    pub(super) fn look(&self, state: &mut State) -> Result<bool, Stop> {
        if self.values.is_empty() {
            return Ok(false);
        }
        let mut changed = self.enter(state)?;
        let page = self.page(state, None)?;
        if let Some(by) = page.impossible() {
            let cost = 1.0 + state.cost(&by);
            let how = How::Equal { by: by.clone() };
            self.add(state, Fact::new(super::form::FALSE, how, None, by, cost));
            return Ok(true);
        }
        for &v in &self.values {
            let (shapes, tests) = (self.forms.shapes(v), self.forms.tests(v));
            if let Some((written, by)) = self.form_here(&page, v) {
                let name = self.forms.call(written).0;
                for (form, &test) in shapes.iter().zip(&tests) {
                    let key = self.forms.key(test);
                    if !state.facts.has(key) && !state.facts.has(-key) && !by.is_empty() {
                        let says = match form.name == name {
                            true => test,
                            false => self.forms.not(test),
                        };
                        changed |= self.silent(state, says, by.clone());
                    }
                }
                continue;
            }
            let denied = |f: &F| state.facts.has(-self.forms.key(*f));
            let (gone, left): (Vec<_>, Vec<_>) = tests.into_iter().partition(denied);
            let gone: Vec<_> = gone.iter().map(|&f| -self.forms.key(f)).collect();
            match left[..] {
                [] => {
                    let how = How::Data;
                    let cost = 1.0 + state.cost(&gone);
                    self.add(state, Fact::new(super::form::FALSE, how, None, gone, cost));
                    return Ok(true);
                }
                [only] if !gone.is_empty() => changed |= self.silent(state, only, gone),
                _ => {}
            }
        }
        Ok(self.enter(state)? || changed)
    }

    /// Once a value has its form, the rules about its parts can be used, and
    /// `A(p(v), ..)` in a rule reads `v`.
    fn enter(&self, state: &mut State) -> Result<bool, Stop> {
        let before = state.opened_values.len();
        for &v in &self.values {
            if state.opened_values.iter().any(|&(_, known)| known == v) {
                continue;
            }
            let mut shapes = self.forms.shapes(v).iter();
            let known = |form: &&Form<'a>| {
                let key = self.forms.key(self.forms.is(v, form));
                state.facts.has(key)
            };
            if let Some(form) = shapes.find(known) {
                let whole = self.forms.whole(v, form);
                state.opened_values.push((whole, v));
            }
        }
        if state.opened_values.len() == before {
            return Ok(false);
        }
        self.spend(1 + self.rows.len())?;
        for row in &self.rows {
            if row.args.iter().all(|&t| self.there(state, t)) {
                let form = self.forms.fold(row.form, &state.opened_values);
                let form = self.forms.tidy(form);
                let args = row.args.iter();
                let args = args.map(|&t| self.forms.folded(t, &state.opened_values));
                let row = Instance {
                    form,
                    args: args.collect(),
                    ..Instance::clone(row)
                };
                self.place(state, form, How::Given(Rc::new(row)));
            }
        }
        Ok(true)
    }

    /// One case for each form that a value may still have, or one form
    /// against all others.
    pub(super) fn matches(&self, state: &State) -> Vec<(Vec<F>, Split)> {
        let forms = self.forms;
        let mut found = vec![];
        for &v in &self.values {
            if state.opened_values.iter().any(|&(_, known)| known == v) || !self.there(state, v) {
                continue;
            }
            let tests = forms.tests(v);
            let denied = |f: &F| state.facts.has(-forms.key(*f));
            let (gone, left): (Vec<_>, Vec<_>) = tests.iter().copied().partition(denied);
            let split = |known, or| Split {
                known,
                or,
                shape: Shape::Match(v),
            };
            let gone: Vec<_> = gone.iter().map(|&f| -forms.key(f)).collect();
            found.push((left.clone(), split(gone, forms.any(&left))));
            if tests.len() > 2 {
                for f in left {
                    found.push((vec![f, forms.not(f)], split(vec![], forms.either(f))));
                }
            }
        }
        found
    }
}
