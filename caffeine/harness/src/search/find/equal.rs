//! Lines that rest on equal terms. The checker's own closure tells which
//! terms the known equations join and by what chain. One line says what is
//! one step to a reader. A long chain is written in parts.
//! [NieuwenhuisOliveras2007] §5, Explain. Adapted: the reasons are read off
//! as a chain with an order, not as a set, so that it can be cut.
use super::form::{F, Forms, Node, T};
use super::key::Key;
use super::state::{Fact, How, State, once};
use super::style::LINKS;
use super::{Search, Stop};
use caffeine_steps::inspection::{Joined, Pair, Why, Written};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The equation under test in `differ`. No fact has this key.
const TRIAL: Key = 0;

/// All terms of a search, and what was last asked about them.
#[derive(Default)]
pub(super) struct Book<'a> {
    written: Written<'a>,
    numbers: BTreeMap<T, usize>,
    terms: BTreeMap<usize, T>,
    last: RefCell<Option<Rc<Page<'a>>>>,
}

/// The equations known somewhere, and the terms that they join.
pub(super) struct Page<'a> {
    keys: Vec<Key>,
    joined: RefCell<Joined<'a>>,
    /// What `keys_of` has answered.
    asked: RefCell<BTreeMap<Vec<Pair>, Vec<Key>>>,
}

impl<'a> Book<'a> {
    pub fn new(forms: &Forms<'a>, terms: &BTreeSet<T>) -> Self {
        let mut book = Self {
            written: forms.data.empty.clone(),
            ..Self::default()
        };
        for &t in terms {
            let number = book.written.add(&forms.written(t));
            book.numbers.insert(t, number);
            book.terms.insert(number, t);
        }
        book
    }
}

impl<'a> Page<'a> {
    fn keys_of(&self, pairs: &[Pair]) -> Vec<Key> {
        if let Some(known) = self.asked.borrow().get(pairs) {
            return known.clone();
        }
        let found = self.joined.borrow_mut().equations(pairs);
        let keys: Vec<_> = found.into_iter().map(|i| self.keys[i]).collect();
        self.asked.borrow_mut().insert(pairs.to_vec(), keys.clone());
        keys
    }

    /// The equations of the first two terms that cannot be equal, but are.
    pub fn impossible(&self) -> Option<Vec<Key>> {
        let all = self.joined.borrow().impossible();
        let all = all.iter().map(|pairs| self.keys_of(pairs));
        all.min_by_key(Vec::len)
    }

    /// The work done since it stood at `before`.
    fn since(&self, before: usize) -> usize {
        self.joined.borrow().work() - before
    }
}

impl<'a> Search<'_, 'a> {
    /// The page's equations, and one more to try.
    pub(super) fn page(&self, state: &State, more: Option<(T, T)>) -> Result<Rc<Page<'a>>, Stop> {
        let number = |t| self.book.numbers.get(&t).copied();
        let row = |key, price, (s, t)| Some((key, (price, number(s)?, number(t)?)));
        let rows = state.facts.iter().filter_map(|(key, fact)| {
            // What is given or supposed is had for nothing.
            let price = (fact.cost - 1.0).max(0.0).ceil() as usize;
            row(*key, price, self.forms.sides(fact.form)?)
        });
        let mut rows: Vec<_> = rows.collect();
        rows.extend(more.and_then(|sides| row(TRIAL, 0, sides)));
        rows.sort_by_key(|(_, (price, ..))| *price);
        let (keys, sides): (Vec<_>, Vec<_>) = rows.into_iter().unzip();
        if let Some(last) = &*self.book.last.borrow()
            && last.keys == keys
            && more.is_none()
        {
            return Ok(last.clone());
        }
        let joined = Joined::new(&self.book.written, &sides);
        self.spend(1 + joined.work())?;
        let joined = RefCell::new(joined);
        let asked = RefCell::default();
        let page = Rc::new(Page {
            keys,
            joined,
            asked,
        });
        if more.is_none() {
            *self.book.last.borrow_mut() = Some(page.clone());
        }
        Ok(page)
    }

    /// The form that a value is written in somewhere, and why it is equal.
    pub(super) fn form_here(&self, page: &Page, v: T) -> Option<(T, Vec<Key>)> {
        let number = *self.book.numbers.get(&v)?;
        let joined = page.joined.borrow();
        let form = joined.form(number)?;
        let pair = joined.pair(number, form)?;
        drop(joined);
        Some((*self.book.terms.get(&form)?, page.keys_of(&[pair])))
    }

    /// The pairs of terms at the same places, if all of them are equal.
    fn pairs(&self, page: &Page, a: &[T], b: &[T]) -> Option<Vec<Pair>> {
        let joined = page.joined.borrow();
        let number = |t| self.book.numbers.get(t).copied();
        let pairs = a.iter().zip(b).filter(|(s, t)| s != t);
        pairs
            .map(|(s, t)| joined.pair(number(s)?, number(t)?))
            .collect()
    }

    /// The equations for a line about these pairs. Where they are many, some
    /// equations are stated for it first.
    fn because(&self, state: &mut State, page: &Page, pairs: &[Pair]) -> Vec<Key> {
        let all = page.keys_of(pairs);
        if all.len() <= LINKS || all.contains(&TRIAL) {
            return all;
        }
        if let [pair] = pairs {
            return self.cut(state, page, *pair);
        }
        let mut by = vec![];
        for &pair in pairs {
            let part = self.because(state, page, &[pair]);
            by.extend(match part.len() {
                0 | 1 => part,
                _ => vec![self.stated(state, pair.ends, part)],
            });
        }
        once(by)
    }

    /// A long chain, cut where a line has enough.
    fn cut(&self, state: &mut State, page: &Page, pair: Pair) -> Vec<Key> {
        let steps = page.joined.borrow_mut().steps(pair);
        let mut by = vec![];
        for step in steps {
            let why = match step.why {
                Why::Equation(i) => vec![page.keys[i]],
                Why::Arguments(pairs) => self.because(state, page, &pairs),
            };
            let both = once(by.iter().chain(&why).copied());
            by = match both.len() > LINKS && !by.is_empty() {
                true => {
                    let so_far = self.stated(state, (pair.ends.0, step.from), by);
                    once([vec![so_far], why].concat())
                }
                false => both,
            };
        }
        by
    }

    fn stated(&self, state: &mut State, (s, t): (usize, usize), by: Vec<Key>) -> Key {
        let terms = &self.book.terms;
        let form = self.forms.equal(terms[&s], terms[&t]);
        self.swapped(state, form, by, &[]);
        self.forms.key(form)
    }

    fn alike(&self, a: F, b: F) -> bool {
        match (self.forms.node(a), self.forms.node(b)) {
            (Node::Atom(p, _), Node::Atom(q, _)) => p == q,
            _ => false,
        }
    }

    /// Whether more than one argument changes on the way to this atom, or
    /// between its two sides. Then a line names all its equations.
    pub fn in_two_places(&self, from: Option<F>, to: F) -> bool {
        let forms = self.forms;
        let plain = |f| match forms.node(f) {
            Node::Not(inner) => inner,
            _ => f,
        };
        let (mut a, mut b) = match (from, forms.sides(to)) {
            (Some(from), _) => (forms.operands(plain(from)), forms.operands(plain(to))),
            (None, Some((s, t))) => (vec![s], vec![t]),
            _ => return false,
        };
        loop {
            let mut apart = a.iter().zip(&b).filter(|(s, t)| s != t);
            let (Some((&s, &t)), None) = (apart.next(), apart.next()) else {
                return a != b;
            };
            let ((f, s), (g, t)) = (forms.call(s), forms.call(t));
            let (Some(s), Some(t), true) = (s, t, f == g) else {
                return false;
            };
            (a, b) = (s.to_vec(), t.to_vec());
        }
    }

    fn swapped(&self, state: &mut State, form: F, by: Vec<Key>, others: &[Key]) -> bool {
        let by = once(by);
        let from = [others, &by].concat();
        if from.is_empty() {
            return false;
        }
        let cost = 1.0 + 0.5 * by.len() as f64 + state.cost(&from);
        self.add(state, Fact::new(form, How::Equal { by }, None, from, cost))
    }

    pub fn swap(&self, state: &mut State) -> Result<bool, Stop> {
        if self.terms.is_empty() {
            return Ok(false);
        }
        let mut changed = false;
        let atoms = self.wanted.iter().copied();
        let atoms: Vec<_> = atoms.filter(|&f| self.forms.is_atom(f)).collect();
        let mut page = self.page(state, None)?;
        for &atom in &atoms {
            if !page.keys.is_empty()
                && !state.facts.has(self.forms.key(atom))
                && self.carry(state, atom, &page)?
            {
                changed = true;
                page = self.page(state, None)?;
            }
        }
        let apart = self.apart(state);
        for &atom in &atoms {
            let key = self.forms.key(atom);
            if let Some(sides) = self.forms.sides(atom)
                && (!apart.is_empty() || !self.forms.shapes(sides.0).is_empty())
                && !state.facts.has(key)
                && !state.facts.has(-key)
            {
                changed |= self.differ(state, atom, sides, &apart)?;
            }
        }
        Ok(changed)
    }

    /// `Q or R` from `P or R` where `P iff Q` is known.
    pub fn rewrite(&self, state: &mut State) -> Result<bool, Stop> {
        let rows = state.facts.list();
        let mut changed = false;
        for (iff, fact) in &rows {
            let Node::Iff(a, b) = self.forms.node(fact.form) else {
                continue;
            };
            for (key, fact) in &rows {
                self.spend(1)?;
                for (a, b) in [(a, b), (b, a)] {
                    let form = self.rewritten(fact.form, a, b);
                    if form != fact.form
                        && key != iff
                        && let Some(&form) = self.wanted.iter().find(|&&f| f == form)
                    {
                        changed |= self.swapped(state, form, vec![*iff], &[*key]);
                    }
                }
            }
        }
        Ok(changed)
    }

    fn rewritten(&self, f: F, a: F, b: F) -> F {
        if self.forms.same(f, a) {
            return b;
        }
        let all = |fs: &[F]| -> Vec<F> { fs.iter().map(|&f| self.rewritten(f, a, b)).collect() };
        match self.forms.node(f) {
            Node::And(fs) => self.forms.all(&all(&fs)),
            Node::Or(fs) => self.forms.any(&all(&fs)),
            Node::Implies(s, t) => {
                let (s, t) = (self.rewritten(s, a, b), self.rewritten(t, a, b));
                self.forms.implies(s, t)
            }
            _ => f,
        }
    }

    /// The atom, or its denial, from the same atom about equal terms.
    fn carry(&self, state: &mut State, atom: F, page: &Page) -> Result<bool, Stop> {
        if let Some((s, t)) = self.forms.sides(atom) {
            self.spend(1)?;
            let Some(pairs) = self.pairs(page, &[s], &[t]) else {
                return Ok(false);
            };
            let by = self.because(state, page, &pairs);
            return Ok(self.swapped(state, atom, by, &[]));
        }
        self.spend(1 + state.facts.count() / 8)?;
        let before = page.since(0);
        let mut changed = false;
        // From the cheapest fact, as long as it can give a better reason.
        let mut rows = state.facts.list();
        rows.sort_by(|a, b| a.1.cost.total_cmp(&b.1.cost));
        for (key, fact) in rows {
            let (form, other) = match self.forms.node(fact.form) {
                Node::Not(inner) => (self.forms.not(atom), inner),
                _ => (atom, fact.form),
            };
            let old = state.facts.get(self.forms.key(form));
            if self.alike(other, atom)
                && old.is_none_or(|old| fact.cost + 1.0 < old.cost)
                && let (a, b) = (self.forms.operands(other), self.forms.operands(atom))
                && let Some(pairs) = self.pairs(page, &a, &b)
                && !pairs.is_empty()
            {
                let by = self.because(state, page, &pairs);
                changed |= self.swapped(state, form, by, &[key]);
            }
        }
        self.spend(page.since(before))?;
        Ok(changed)
    }

    /// The facts that keep terms apart: `not s = t`, or `P(s)` and `not P(t)`.
    fn apart(&self, state: &State) -> Vec<Apart> {
        let mut found = vec![];
        for (denial, fact) in state.facts.iter() {
            let Node::Not(inner) = self.forms.node(fact.form) else {
                continue;
            };
            if let Some((s, t)) = self.forms.sides(inner) {
                found.push((vec![s], vec![t], vec![*denial]));
                continue;
            }
            for (key, fact) in state.facts.iter() {
                if self.alike(fact.form, inner) {
                    let (a, b) = (self.forms.operands(fact.form), self.forms.operands(inner));
                    found.push((a, b, vec![*key, *denial]));
                }
            }
        }
        found.sort_by(|a, b| state.cost(&a.2).total_cmp(&state.cost(&b.2)));
        found
    }

    /// `P(a)` and `not P(b)` give `not a = b`.
    fn differ(
        &self,
        state: &mut State,
        atom: F,
        sides: (T, T),
        apart: &[Apart],
    ) -> Result<bool, Stop> {
        let page = self.page(state, Some(sides))?;
        self.spend(1 + apart.len() / 4)?;
        let before = page.since(0);
        let mut changed = false;
        let form = self.forms.not(atom);
        if let Some(by) = page.impossible().filter(|by| by.contains(&TRIAL)) {
            let by = by.into_iter().filter(|&key| key != TRIAL).collect();
            changed |= self.swapped(state, form, by, &[]);
        }
        for (a, b, facts) in apart {
            let old = state.facts.get(self.forms.key(form));
            if old.is_some_and(|old| old.cost <= state.cost(facts) + 1.0) {
                continue;
            }
            let Some(pairs) = self.pairs(&page, a, b) else {
                continue;
            };
            let by = page.keys_of(&pairs);
            if by.contains(&TRIAL) {
                let by = by.into_iter().filter(|&key| key != TRIAL).collect();
                changed |= self.swapped(state, form, by, facts);
            }
        }
        self.spend(page.since(before))?;
        Ok(changed)
    }
}

/// Two lists of terms that are not all equal, and the facts that say so.
type Apart = (Vec<T>, Vec<T>, Vec<Key>);
