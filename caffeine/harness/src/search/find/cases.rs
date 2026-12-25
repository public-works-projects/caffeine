//! Facts seen by looking at every side of an "or" at once, and facts
//! whose denial cannot be. Each look goes one rule deep.
use super::form::{F, FALSE, Node};
use super::key::Key;
use super::state::{Fact, How, State};
use super::style::Impossible;
use super::{Search, Stop};
use std::collections::VecDeque;
use std::rc::Rc;

/// What a hypothetical place rests on outside itself.
#[derive(Default)]
pub(super) struct Needs {
    pub rules: Vec<Key>,
    pub facts: Vec<Key>,
    /// Some step inside reads a rule against its direction.
    indirect: bool,
}

/// Rules by their conditions, and "or"s.
pub(super) type Covering = (Vec<(F, Key)>, Vec<(Key, F)>);

fn push(list: &mut Vec<Key>, key: Key) {
    if !list.contains(&key) {
        list.push(key);
    }
}

// [BelovEtAl2012] §2, Algorithm 1: take one away, and keep it out if the
// rest is still enough. One pass leaves nothing idle, since fewer facts
// never give more. Adapted from clauses to facts, with a least number.
/// Drop what is not needed, one after another.
fn thin<X: Clone>(list: &mut Vec<X>, least: usize, enough: impl Fn(&[X]) -> bool) {
    let mut i = 0;
    while i < list.len() && list.len() > least {
        let mut fewer = list.clone();
        fewer.remove(i);
        if enough(&fewer) {
            *list = fewer;
        } else {
            i += 1;
        }
    }
}

impl Search<'_, '_> {
    /// The known "or"s none of whose sides is settled as true.
    pub fn open_ors(&self, state: &State) -> Vec<(Key, Rc<[F]>)> {
        let mut found = vec![];
        for (key, fact) in state.facts.iter() {
            if let Node::Or(sides) = self.forms.node(self.forms.plain(fact.form))
                && !matches!(fact.how, How::Part)
                && !sides.iter().any(|&side| self.holds(state, side))
            {
                found.push((*key, sides));
            }
        }
        found
    }

    pub fn needs(&self, state: &State, keys: &[Key], level: usize, needs: &mut Needs) {
        let mut open: VecDeque<_> = keys.iter().copied().collect();
        let mut seen = std::collections::BTreeSet::new();
        while let Some(key) = open.pop_front() {
            if !seen.insert(key) {
                continue;
            }
            let fact = &state.facts[key];
            if fact.level <= level {
                let rule = matches!(fact.how, How::Given(_) | How::Had { .. })
                    && matches!(
                        self.forms.node(fact.form),
                        Node::Implies(..) | Node::Or(_) | Node::Iff(..)
                    );
                push(
                    if rule {
                        &mut needs.rules
                    } else {
                        &mut needs.facts
                    },
                    key,
                );
                continue;
            }
            needs.indirect |=
                matches!(fact.how, How::Backwards | How::Narrowed | How::Equal { .. });
            open.extend(fact.inputs());
        }
    }

    /// One closing "or" for a goal that each case reaches by one rule.
    pub fn cover(&self, state: &mut State, goal: F) -> Result<bool, Stop> {
        let mut wanted = self.wanted.clone();
        wanted.extend(self.forms.parts(goal).iter());
        wanted.push(goal);
        let mut open = vec![];
        for f in wanted {
            if self.unknown(state, f) && !open.contains(&f) {
                open.push(f);
            }
        }
        for (key, sides) in self.open_ors(state) {
            if self.cover_known(state, key, &sides, &open)? {
                return Ok(true);
            }
        }
        let mut changed = false;
        for f in open {
            changed |= self.cover_conditions(state, f)?;
        }
        Ok(changed)
    }

    fn cover_known(
        &self,
        state: &mut State,
        key: Key,
        sides: &[F],
        open: &[F],
    ) -> Result<bool, Stop> {
        let mut arms = vec![];
        for &side in sides {
            let mut arm = self.under(state, side)?;
            self.step(&mut arm, true)?;
            if arm.clash.is_some() {
                return Ok(false);
            }
            arms.push(arm);
        }
        let mut changed = false;
        for &f in open {
            if self.forms.key(f) == key || sides.contains(&f) {
                continue;
            }
            let values: Vec<_> = arms.iter().map(|arm| self.truth(arm, f)).collect();
            if values.iter().any(|(value, _)| *value != Some(true)) {
                continue;
            }
            let mut needs = Needs::default();
            for (arm, (_, keys)) in arms.iter().zip(&values) {
                self.needs(arm, keys, state.level, &mut needs);
            }
            let cost = 2.0 + state.facts[key].cost;
            let cost = cost + needs.rules.len() as f64 + 0.5 * sides.len() as f64;
            let how = How::Cover {
                rules: needs.rules,
                cases: sides.to_vec(),
            };
            changed |= self.add(state, Fact::new(f, how, Some(key), needs.facts, cost));
        }
        Ok(changed)
    }

    /// Rules for the same result whose conditions leave no case out, with
    /// the known "or"s that say so.
    pub fn covering(&self, state: &State, goal: F) -> Result<Option<Covering>, Stop> {
        let mut rules = vec![];
        let mut ors = vec![];
        for (key, fact) in state.facts.iter() {
            if matches!(fact.how, How::Part) {
                continue;
            }
            match self.forms.node(self.forms.plain(fact.form)) {
                Node::Implies(a, b)
                    if self
                        .forms
                        .parts(b)
                        .iter()
                        .any(|&f| self.forms.same(f, goal))
                        && self.unknown(state, a) =>
                {
                    rules.push((a, *key));
                }
                Node::Or(_) => ors.push((*key, fact.form)),
                _ => {}
            }
        }
        if !(2..=8).contains(&rules.len()) {
            return Ok(None);
        }
        self.spend(200)?;
        let covered = |rules: &[(F, Key)], ors: &[(Key, F)]| {
            let cases: Vec<_> = rules.iter().map(|(f, _)| *f).collect();
            let known: Vec<_> = ors.iter().map(|(_, f)| *f).collect();
            self.forms.follows(&known, self.forms.any(&cases))
        };
        if covered(&rules, &[]) {
            ors.clear();
        } else if !covered(&rules, &ors) {
            return Ok(None);
        }
        thin(&mut rules, 2, |rules| covered(rules, &ors));
        thin(&mut ors, 0, |ors| covered(&rules, ors));
        Ok(Some((rules, ors)))
    }

    fn cover_conditions(&self, state: &mut State, goal: F) -> Result<bool, Stop> {
        let Some((rules, ors)) = self.covering(state, goal)? else {
            return Ok(false);
        };
        let cases: Vec<_> = rules.iter().map(|(f, _)| *f).collect();
        let atoms: usize = cases.iter().map(|&f| self.forms.atoms(f).len()).sum();
        let cost = 2.0 + cases.len() as f64 + 0.5 * atoms as f64;
        let how = How::Cover {
            rules: rules.iter().map(|(_, key)| *key).collect(),
            cases,
        };
        let from = ors.iter().map(|(key, _)| *key).collect();
        Ok(self.add(state, Fact::new(goal, how, None, from, cost)))
    }

    /// Find cases that two rules rule out between them.
    pub fn refute(&self, state: &mut State, goal: F) -> Result<bool, Stop> {
        let mut cases = vec![];
        if self.direct.get() {
            return Ok(false);
        }
        if let Node::Not(inner) = self.forms.node(goal) {
            cases.push(inner);
        }
        for &f in &self.wanted {
            for atom in self.forms.atoms(f) {
                for case in [atom, self.forms.not(atom)] {
                    if !cases.contains(&case) {
                        cases.push(case);
                    }
                }
            }
        }
        let mut changed = false;
        for case in cases {
            // Whether a value has a form is for a `match` to ask.
            let positive = match self.forms.node(case) {
                Node::Not(inner) => inner,
                _ => case,
            };
            if self.unknown(state, case)
                && self.forms.test(positive).is_none()
                && self.speaks(state, case)
                && let Some(fact) = self.refuted(state, case)?
            {
                changed |= self.add(state, fact);
                if state.clash.is_some() {
                    return Ok(true);
                }
            }
        }
        Ok(changed)
    }

    // Local derivation: suppose one case and read each rule at most twice. A
    // clash gives the denial of the case. It is right because the clash rests
    // on that supposition and on facts from outside.
    pub fn refuted(&self, state: &State, case: F) -> Result<Option<Fact>, Stop> {
        let mut inside = self.under(state, case)?;
        self.step(&mut inside, true)?;
        let direct = inside.clash.is_some();
        if !direct {
            self.step(&mut inside, true)?;
        }
        let Some(key) = inside.clash.filter(|key| key.abs() != 1) else {
            return Ok(None);
        };
        if !direct && self.style.impossible == Impossible::Named {
            return Ok(None);
        }
        // A case that denies itself outright is an arm of its own split.
        let supposed = |key: Key| {
            let fact = &inside.facts[key];
            let whole = match (&fact.how, fact.rule) {
                (How::Part, Some(whole)) => &inside.facts[whole],
                _ => fact,
            };
            fact.level > state.level && matches!(whole.how, How::Supposed)
        };
        if supposed(key) || supposed(-key) {
            return Ok(None);
        }
        let denial = matches!(self.forms.node(inside.facts[key].form), Node::Not(_));
        let on = if denial { -key } else { key };
        let mut needs = Needs::default();
        self.needs(&inside, &[on, -on], state.level, &mut needs);
        if needs.indirect {
            return Ok(None);
        }
        let cost = 2.5 + needs.rules.len() as f64 + state.cost(&needs.facts);
        let how = How::Refuted {
            rules: needs.rules,
            on: inside.facts[on].form,
            inside: Rc::new(inside),
        };
        let form = self.forms.denied(case);
        Ok(Some(Fact::new(form, how, None, needs.facts, cost)))
    }

    /// Whether the cases are one two-way split after another, so that a
    /// reader sees at once that none is missing.
    pub fn plainly_complete(&self, cases: &[F]) -> bool {
        let cases: Vec<Vec<F>> = cases
            .iter()
            .map(|&f| self.forms.parts(f).to_vec())
            .collect();
        self.two_way(cases)
    }

    // Local derivation: the cases are the leaves of a tree of yes-or-no splits.
    // Each step finds an atom that every case settles, so no case is missing
    // and no two overlap.
    fn two_way(&self, cases: Vec<Vec<F>>) -> bool {
        if let [only] = cases.as_slice() {
            return only.is_empty();
        }
        let positive = |f| match self.forms.node(f) {
            Node::Not(inner) if f != FALSE => inner,
            _ => f,
        };
        let pivots: std::collections::BTreeSet<_> =
            cases.iter().flatten().map(|&f| positive(f)).collect();
        pivots.into_iter().any(|pivot| {
            let with = |f: F| -> Vec<Vec<F>> {
                let cases = cases.iter().filter(|case| case.contains(&f));
                let rest = cases.map(|case| case.iter().copied().filter(|&g| g != f).collect());
                rest.collect()
            };
            let (yes, no) = (with(pivot), with(self.forms.not(pivot)));
            !yes.is_empty()
                && !no.is_empty()
                && yes.len() + no.len() == cases.len()
                && self.two_way(yes)
                && self.two_way(no)
        })
    }
}
