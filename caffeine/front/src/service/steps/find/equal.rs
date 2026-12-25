//! Lines that swap equal terms. Only terms already written are visited,
//! and one line uses at most `SWAPS` known equations.
use super::form::{F, Node, T};
use super::key::Key;
use super::state::{Fact, How, State, once};
use super::style::SWAPS;
use super::{Search, Stop};
use std::collections::BTreeMap;

/// The equation under test in `differ`. No fact has this key.
const TRIAL: Key = 0;

struct Equation {
    key: Key,
    sides: (T, T),
}

/// Each term reached, with the equations used on the way.
type Reached = BTreeMap<T, Vec<Key>>;

impl Search<'_, '_> {
    fn equations(&self, state: &State) -> Vec<Equation> {
        let rows = state.facts.iter();
        let rows = rows.filter_map(|(key, fact)| {
            let sides = self.forms.sides(fact.form)?;
            Some(Equation { key: *key, sides })
        });
        rows.collect()
    }

    fn replaced(&self, t: T, from: T, to: T, out: &mut Vec<T>) {
        if t == from {
            out.push(to);
        }
        let (name, args) = self.forms.call(t);
        for (i, &arg) in args.iter().flat_map(|args| args.iter()).enumerate() {
            let mut inner = vec![];
            self.replaced(arg, from, to, &mut inner);
            for new in inner {
                let mut args = args.as_ref().unwrap().to_vec();
                args[i] = new;
                out.push(self.forms.make(name, Some(args.into())));
            }
        }
    }

    // Local derivation: a breadth-first walk that swaps one subterm at a time.
    // Each step uses one known equation, so each path is a true chain. Unlike
    // [NieuwenhuisOliveras2007] §5 it visits written terms only and stops after
    // SWAPS steps, so it can miss an equation that follows.
    fn reach(&self, start: T, equations: &[Equation], swaps: usize) -> Result<Reached, Stop> {
        let mut seen = BTreeMap::from([(start, vec![])]);
        let mut last = vec![start];
        for _ in 0..swaps {
            let mut next = vec![];
            for t in last {
                self.spend(1 + equations.len() / 4)?;
                for equation in equations {
                    let (a, b) = equation.sides;
                    for (from, to) in [(a, b), (b, a)] {
                        let mut found = vec![];
                        self.replaced(t, from, to, &mut found);
                        for new in found {
                            if self.terms.contains(&new) && !seen.contains_key(&new) {
                                let mut path: Vec<Key> = seen[&t].clone();
                                path.push(equation.key);
                                seen.insert(new, path);
                                next.push(new);
                            }
                        }
                    }
                }
            }
            last = next;
        }
        Ok(seen)
    }

    /// The equations that turn one atom into the other, argument by argument.
    fn meet(&self, a: F, b: F, equations: &[Equation]) -> Result<Option<Vec<Key>>, Stop> {
        let mut used = vec![];
        for (s, t) in self
            .forms
            .operands(a)
            .into_iter()
            .zip(self.forms.operands(b))
        {
            match self.reach(s, equations, SWAPS)?.remove(&t) {
                Some(path) => used.extend(path),
                None => return Ok(None),
            }
        }
        Ok((used.len() <= SWAPS).then_some(used))
    }

    fn alike(&self, a: F, b: F) -> bool {
        match (self.forms.node(a), self.forms.node(b)) {
            (Node::Atom(p, _), Node::Atom(q, _)) => p == q,
            _ => false,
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

    pub fn swap(&self, state: &mut State, between: bool) -> Result<bool, Stop> {
        if self.terms.is_empty() {
            return Ok(false);
        }
        let equations = self.equations(state);
        let mut changed = false;
        let atoms = self.wanted.iter().copied();
        let atoms: Vec<_> = atoms.filter(|&f| self.forms.is_atom(f)).collect();
        for &atom in &atoms {
            if !state.facts.has(self.forms.key(atom)) {
                changed |= self.carry(state, atom, &equations)?;
            }
        }
        for &atom in &atoms {
            let key = self.forms.key(atom);
            if let Some(sides) = self.forms.sides(atom)
                && !state.facts.has(key)
                && !state.facts.has(-key)
            {
                changed |= self.differ(state, atom, sides)?;
            }
        }
        if between {
            changed |= self.between(state, &equations)?;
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
    fn carry(&self, state: &mut State, atom: F, equations: &[Equation]) -> Result<bool, Stop> {
        if let Some((s, t)) = self.forms.sides(atom) {
            let path = self.reach(s, equations, SWAPS)?.remove(&t);
            return Ok(path.is_some_and(|path| self.swapped(state, atom, path, &[])));
        }
        let mut changed = false;
        if equations.is_empty() {
            return Ok(false);
        }
        for (key, fact) in state.facts.list() {
            let (form, other) = match self.forms.node(fact.form) {
                Node::Not(inner) => (self.forms.not(atom), inner),
                _ => (atom, fact.form),
            };
            if self.alike(other, atom)
                && let Some(by) = self.meet(other, atom, equations)?
                && !by.is_empty()
            {
                changed |= self.swapped(state, form, by, &[key]);
            }
        }
        Ok(changed)
    }

    /// `P(a)` and `not P(b)` give `not a = b`.
    fn differ(&self, state: &mut State, atom: F, sides: (T, T)) -> Result<bool, Stop> {
        let mut equations = self.equations(state);
        equations.push(Equation { key: TRIAL, sides });
        let rows = state.facts.list();
        let mut changed = false;
        let mut found = |state: &mut State, by: Option<Vec<Key>>, others: &[Key]| {
            if let Some(by) = by.filter(|by| by.contains(&TRIAL)) {
                let by = by.into_iter().filter(|&key| key != TRIAL).collect();
                changed |= self.swapped(state, self.forms.not(atom), by, others);
            }
        };
        for (denial, fact) in &rows {
            let Node::Not(inner) = self.forms.node(fact.form) else {
                continue;
            };
            if let Some((s, t)) = self.forms.sides(inner) {
                let by = self.reach(s, &equations, SWAPS)?.remove(&t);
                found(state, by, &[*denial]);
                continue;
            }
            for (key, fact) in &rows {
                if self.alike(fact.form, inner) {
                    let by = self.meet(fact.form, inner, &equations)?;
                    found(state, by, &[*key, *denial]);
                }
            }
        }
        Ok(changed)
    }

    // Equations nobody asked for, between terms of the page, at most two
    // swaps each. They are tried when nothing else moves.
    fn between(&self, state: &mut State, equations: &[Equation]) -> Result<bool, Stop> {
        let mut changed = false;
        let size = |t| self.forms.show_term(t).len();
        for &s in &self.terms {
            for (t, by) in self.reach(s, equations, 2)? {
                if !by.is_empty() && size(s) >= size(t) {
                    changed |= self.swapped(state, self.forms.equal(s, t), by, &[]);
                }
            }
        }
        Ok(changed)
    }
}
