//! What is known at one place of a proof. Each fact keeps the one reason
//! it will be written with, and what a reader pays for it so far.
use super::form::{F, Node, T};
use super::key::Key;
use super::link::Instance;
use super::plan::Split;
use super::{Search, Stop};
use std::collections::BTreeMap;
use std::rc::Rc;

pub(super) enum How {
    /// A rule Z3 asked for, not on the page yet.
    Given(Rc<Instance>),
    /// The guard of an arm, or an `assume`.
    Supposed,
    /// On the page already. `whole` is a line that only states a rule.
    /// `arm` is what a finished arm gives.
    Had {
        whole: bool,
        arm: bool,
    },
    /// One part of the "and" named as the rule.
    Part,
    Forwards,
    Backwards,
    /// The rule is an "or" that lost its other sides.
    Narrowed,
    /// Every side of an "or" gives it, by one rule each.
    Cover {
        rules: Vec<Key>,
        cases: Vec<F>,
    },
    /// Two rules disagree on `on` once the denial of this is supposed.
    Refuted {
        rules: Vec<Key>,
        on: F,
        inside: Rc<State>,
    },
    Equal {
        by: Vec<Key>,
    },
    /// The checker knows it of all values, given what it comes from.
    Data,
    /// The arms of one block share it. `needs` is what they take from
    /// outside for it.
    Joined {
        join: Rc<Join>,
        needs: Vec<Key>,
    },
}

pub(super) struct Join {
    pub arms: Vec<State>,
    pub split: Split,
    /// What the arms take from outside for all that they share. It is
    /// written as one block, so none of it may rest on the block.
    pub rests: Vec<Key>,
}

pub(super) struct Fact {
    pub form: F,
    pub how: How,
    pub rule: Option<Key>,
    pub from: Vec<Key>,
    pub cost: f64,
    pub level: usize,
}

impl Fact {
    fn inner(&self) -> &[Key] {
        match &self.how {
            How::Cover { rules, .. } | How::Refuted { rules, .. } => rules,
            How::Joined { needs, .. } => needs,
            _ => &[],
        }
    }
    /// The keys of all facts this one rests on directly.
    pub fn inputs(&self) -> impl Iterator<Item = Key> + '_ {
        let rest = self.from.iter().chain(self.inner());
        self.rule.iter().chain(rest).copied()
    }
    fn settled(&self) -> bool {
        matches!(self.how, How::Given(_) | How::Supposed | How::Had { .. })
    }
}

/// Facts in the order they were first found.
#[derive(Clone, Default)]
pub(super) struct Facts {
    rows: Vec<(Key, Rc<Fact>)>,
    index: BTreeMap<Key, usize>,
}

impl Facts {
    pub fn get(&self, key: Key) -> Option<&Rc<Fact>> {
        self.index.get(&key).map(|&i| &self.rows[i].1)
    }
    pub fn has(&self, key: Key) -> bool {
        self.index.contains_key(&key)
    }
    fn put(&mut self, key: Key, fact: Fact) {
        let next = self.rows.len();
        let at = *self.index.entry(key).or_insert(next);
        if at == next {
            self.rows.push((key, Rc::new(fact)));
        } else {
            self.rows[at].1 = Rc::new(fact);
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = &(Key, Rc<Fact>)> {
        self.rows.iter()
    }
    pub fn count(&self) -> usize {
        self.rows.len()
    }
    pub fn list(&self) -> Vec<(Key, Rc<Fact>)> {
        self.rows.clone()
    }
}

impl std::ops::Index<Key> for Facts {
    type Output = Rc<Fact>;
    fn index(&self, key: Key) -> &Rc<Fact> {
        self.get(key).expect("a fact at this place")
    }
}

#[derive(Clone, Default)]
pub(super) struct State {
    pub facts: Facts,
    pub level: usize,
    /// A key that holds together with its denial.
    pub clash: Option<Key>,
    pub guard: Option<F>,
    /// Each formula that was supposed, as a whole.
    pub opened: Vec<Key>,
    /// The values whose form is known, each after its `A(p(v), ..)`.
    pub opened_values: Vec<(T, T)>,
}

impl State {
    /// The two sides of the clash, as far as they are facts.
    pub fn clashing(&self) -> Vec<Key> {
        let both = self.clash.into_iter().flat_map(|key| [key, -key]);
        both.filter(|&key| self.facts.has(key)).collect()
    }

    fn rests_on(&self, fact: &Fact, key: Key) -> bool {
        let mut open: Vec<_> = fact.inputs().collect();
        let mut seen = std::collections::BTreeSet::new();
        while let Some(next) = open.pop() {
            if next == key {
                return true;
            }
            if seen.insert(next)
                && let Some(fact) = self.facts.get(next)
            {
                if let How::Joined { join, .. } = &fact.how {
                    open.extend(&join.rests);
                }
                open.extend(fact.inputs());
            }
        }
        false
    }

    fn clash_at(&mut self, key: Key) {
        if self.clash.is_none() && self.facts.has(-key) {
            self.clash = Some(key);
        }
    }

    pub fn cost(&self, keys: &[Key]) -> f64 {
        keys.iter().map(|&key| self.facts[key].cost).sum()
    }
}

/// A truth value and the facts it was read from.
pub(super) type Reading = (Option<bool>, Vec<Key>);

pub(super) fn once(keys: impl IntoIterator<Item = Key>) -> Vec<Key> {
    let mut list = vec![];
    for key in keys {
        if !list.contains(&key) {
            list.push(key);
        }
    }
    list
}

impl Search<'_, '_> {
    // [Nederhof2003] §§3–4, Knuth's algorithm for the cheapest derivation: a
    // cost never falls below that of its premises. Adapted: rounds instead of a
    // queue, so a fact may be replaced by a cheaper one. `rests_on` stops
    // circles. A premise used twice is paid twice. Local: what a block shares
    // or covers has a flat cost, so there the least cost is not assured.
    /// Add a fact unless a better reason for it is known.
    pub fn add(&self, state: &mut State, mut fact: Fact) -> bool {
        fact.level = state.level;
        let (key, form, cost) = (self.forms.key(fact.form), fact.form, fact.cost);
        if key.abs() == 1 {
            if key == -1 && state.clash.is_none() && !state.facts.has(key) {
                state.clash = Some(key);
                state.facts.put(key, fact);
            }
            return false;
        }
        if let Some(old) = state.facts.get(key)
            && (old.settled()
                || old.level < state.level
                || old.cost <= cost + 1e-9
                || state.rests_on(&fact, key))
        {
            return false;
        }
        state.facts.put(key, fact);
        self.add_parts(state, form, key, cost);
        state.clash_at(key);
        true
    }

    fn add_parts(&self, state: &mut State, form: F, key: Key, cost: f64) {
        if let Node::And(parts) = self.forms.node(self.forms.plain(form)) {
            for &form in parts.iter() {
                self.add(state, Fact::new(form, How::Part, Some(key), vec![], cost));
            }
        }
    }

    pub fn suppose(&self, state: &mut State, form: F) {
        for &part in self.forms.parts(self.forms.plain(form)).iter() {
            self.add(state, Fact::new(part, How::Supposed, None, vec![], 0.0));
        }
        let key = self.forms.key(form);
        state.opened.push(key);
        if key.abs() != 1 && !state.facts.has(key) {
            let mut whole = Fact::new(form, How::Supposed, None, vec![], 0.0);
            whole.level = state.level;
            state.facts.put(key, whole);
        }
    }

    /// Put a row down as it stands, before anything is derived.
    pub fn place(&self, state: &mut State, form: F, how: How, from: Vec<Key>) {
        let key = self.forms.key(form);
        let old = state.facts.get(key);
        let had = matches!(how, How::Had { .. });
        if key == 1 || old.is_some_and(|old| !(had && matches!(old.how, How::Part))) {
            return;
        }
        let cost = if had { 0.0 } else { 1.0 + state.cost(&from) };
        let mut fact = Fact::new(form, how, None, from, cost);
        fact.level = state.level;
        state.facts.put(key, fact);
        self.add_parts(state, form, key, cost);
        if key == -1 {
            state.clash = Some(key);
        }
        state.clash_at(key);
    }

    /// The truth of a formula as far as the facts settle it.
    pub fn truth(&self, state: &State, f: F) -> Reading {
        if let Some(value) = self.forms.fixed(f) {
            return (Some(value), vec![]);
        }
        let key = self.forms.key(f);
        for (key, value) in [(key, true), (-key, false)] {
            if state.facts.has(key) {
                return (Some(value), vec![key]);
            }
        }
        match self.forms.node(f) {
            Node::True | Node::Atom(..) | Node::Equal(..) => (None, vec![]),
            Node::Not(f) => {
                let (value, keys) = self.truth(state, f);
                (value.map(|v| !v), keys)
            }
            Node::And(fs) => self.among(state, &fs, false),
            Node::Or(fs) => self.among(state, &fs, true),
            Node::Implies(a, b) => self.among(state, &[self.forms.denied(a), b], true),
            Node::Iff(a, b) => match (self.truth(state, a), self.truth(state, b)) {
                ((Some(a), p), (Some(b), q)) => (Some(a == b), once([p, q].concat())),
                _ => (None, vec![]),
            },
        }
    }

    // One member with the value `stop` settles the whole.
    fn among(&self, state: &State, fs: &[F], stop: bool) -> Reading {
        let values: Vec<_> = fs.iter().map(|&f| self.truth(state, f)).collect();
        let settling = values.iter().filter(|(value, _)| *value == Some(stop));
        let costs = settling.map(|(_, keys)| (state.cost(keys), keys));
        if let Some((_, keys)) = costs.min_by(|a, b| a.0.total_cmp(&b.0)) {
            return (Some(stop), keys.clone());
        }
        if values.iter().any(|(value, _)| value.is_none()) {
            return (None, vec![]);
        }
        let keys = values.into_iter().flat_map(|(_, keys)| keys);
        (Some(!stop), once(keys))
    }

    pub fn holds(&self, state: &State, f: F) -> bool {
        self.truth(state, f).0 == Some(true)
    }
    pub fn unknown(&self, state: &State, f: F) -> bool {
        self.truth(state, f).0.is_none()
    }

    /// The same place with one more supposition.
    pub fn under(&self, state: &State, guard: F) -> Result<State, Stop> {
        self.spend(1 + state.facts.rows.len() / 8)?;
        let mut inner = state.clone();
        inner.level += 1;
        inner.guard = Some(guard);
        self.suppose(&mut inner, guard);
        Ok(inner)
    }
}

impl Fact {
    pub fn new(form: F, how: How, rule: Option<Key>, from: Vec<Key>, cost: f64) -> Self {
        Self {
            form,
            how,
            rule,
            from,
            cost,
            level: 0,
        }
    }
}
