//! Which values of a proof get a `match`, and what the rules say once a
//! value has a form.
use super::data::Form;
use super::form::{F, Node, T};
use super::key::Key;
use super::link::Instance;
use super::plan::{Shape, Split};
use super::state::{Fact, How, State};
use super::{Search, Stop};
use std::collections::BTreeSet;
use std::rc::Rc;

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
        self.values = self.worth_opening(&terms, said);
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
        let lists = [plain.clone(), [plain, bare].concat()];
        for row in &self.rows {
            for list in &lists {
                let form = forms.tidy(forms.fold(row.form, list, said));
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

    /// The values whose form can matter. A part of a value is one only where
    /// something speaks of its own parts or sets a form at its place.
    fn worth_opening(&self, terms: &BTreeSet<T>, said: &[F]) -> Vec<T> {
        let forms = self.forms;
        let mut calls: Vec<(&str, Rc<[T]>)> = vec![];
        calls.extend(terms.iter().map(|&t| (forms.call(t).0, forms.args(t))));
        let parts = calls.iter().filter(|(name, args)| {
            args.len() == 1
                && !forms.data.sorts.contains_key(name)
                && forms.data.named(name).is_none()
        });
        let mut found: Vec<T> = parts.map(|(_, args)| args[0]).collect();
        for &atom in said {
            match forms.node(atom) {
                Node::Atom(name, args) => calls.push((name, args)),
                Node::Equal(s, t) => found.extend([s, t]),
                _ => {}
            }
        }
        let mut formed = BTreeSet::new();
        for (name, args) in &calls {
            let places = args.iter().enumerate();
            let places = places.filter(|(_, t)| forms.form_of(**t).is_some());
            formed.extend(places.map(|(place, _)| (*name, place)));
        }
        for (name, args) in &calls {
            let places = args.iter().enumerate();
            let places = places.filter(|(place, _)| formed.contains(&(*name, *place)));
            found.extend(places.map(|(_, &t)| t));
        }
        found.extend(
            terms
                .iter()
                .filter(|&&t| forms.data.sorts.contains_key(forms.call(t).0)),
        );
        found.retain(|&t| !forms.shapes(t).is_empty() && forms.form_of(t).is_none());
        let made = terms.iter().filter(|&&t| forms.form_of(t).is_some());
        let made: Vec<_> = made.copied().collect();
        for v in found.clone() {
            made.iter().for_each(|&t| forms.inside(v, t, &mut found));
        }
        let limit = forms.depth(self.goal);
        found.retain(|&v| forms.part_of_part(v) <= limit);
        let found: BTreeSet<_> = found.into_iter().collect();
        found.into_iter().collect()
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
        self.spend(1 + self.rows.len() * (1 + state.opened_values.len()))?;
        for row in &self.rows {
            if row.args.iter().all(|&t| self.there(state, t)) {
                let (mut form, mut known) = self.fold_here(state, row.form);
                if form == super::form::FALSE {
                    // The rule itself says why this case cannot be.
                    (form, known) = (row.form, vec![]);
                }
                let args = row.args.iter();
                let args = args.map(|&t| self.forms.folded(t, &state.opened_values));
                let row = Instance {
                    form,
                    args: args.collect(),
                    ..Instance::clone(row)
                };
                let from = known.iter().map(|&(whole, v)| self.forms.equal(v, whole));
                let from = from.map(|f| self.forms.key(f)).collect();
                self.place(state, form, How::Given(Rc::new(row)), from);
            }
        }
        Ok(true)
    }

    /// Whether the atom is another one here: `P(Cons(h, t))` is `P(v)`.
    pub(super) fn reads_other(&self, state: &State, atom: F) -> bool {
        let known = &state.opened_values;
        !known.is_empty() && self.forms.fold(atom, known, &[]) != atom
    }

    /// The formula as it reads here, and the forms of values that this takes.
    fn fold_here(&self, state: &State, form: F) -> (F, Vec<(T, T)>) {
        let read = |known: &[_]| {
            let folded = self.forms.fold(form, known, &self.wanted);
            self.forms.tidy(folded)
        };
        let mut known = state.opened_values.clone();
        let whole = read(&known);
        let mut i = 0;
        while i < known.len() {
            let left = known.remove(i);
            if read(&known) != whole {
                known.insert(i, left);
                i += 1;
            }
        }
        (whole, known)
    }

    /// The next value to open: one of the goal's or a part of one, and no
    /// part before its value.
    pub(super) fn next_match(&self, state: &State, goal: F) -> Option<(Vec<F>, Split)> {
        let forms = self.forms;
        let mut said = BTreeSet::new();
        for t in forms.atoms(goal).iter().flat_map(|&f| forms.operands(f)) {
            forms.subterms(t, &mut said);
        }
        let mut found = self.matches(state);
        found.retain(|(sides, _)| sides.iter().all(|&f| forms.test(f).is_some()));
        found.into_iter().min_by_key(|(_, split)| {
            let Shape::Match(v) = split.shape else {
                unreachable!("only forms are asked for")
            };
            let mut inside = BTreeSet::new();
            forms.subterms(v, &mut inside);
            (inside.is_disjoint(&said), inside.len())
        })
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
