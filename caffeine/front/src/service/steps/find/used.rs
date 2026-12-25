//! What a plan rests on, walked back from its goals. Of an "and" only the
//! parts found here are written.
use super::Search;
use super::key::Key;
use super::plan::{End, Plan};
use super::state::{Fact, How, Join, State};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Default)]
pub(super) struct Used {
    seen: BTreeSet<(Key, *const Fact)>,
    /// The parts used of each "and".
    pub parts: BTreeMap<Key, BTreeSet<Key>>,
    /// Facts used as they stand.
    pub wholes: BTreeSet<Key>,
    joined: BTreeMap<*const Join, Vec<Key>>,
}

impl Used {
    pub fn by(search: &Search, plan: &Plan) -> Self {
        let mut used = Self::default();
        used.plan(search, plan);
        used
    }

    /// The facts that the lines after a block take from it.
    pub fn joined(&self, join: &Rc<Join>) -> &[Key] {
        &self.joined[&Rc::as_ptr(join)]
    }

    fn plan(&mut self, search: &Search, plan: &Plan) {
        match &plan.end {
            End::Known(keys) => self.trail(search, &plan.state, keys.clone()),
            End::Clash => self.trail(search, &plan.state, plan.state.clashing()),
            End::Split(arms, split) => {
                self.trail(search, &plan.state, split.rule.into_iter().collect());
                for arm in arms {
                    self.plan(search, arm);
                }
            }
        }
    }

    fn trail(&mut self, search: &Search, state: &State, mut open: Vec<Key>) {
        while let Some(key) = open.pop() {
            let Some(fact) = state.facts.get(key) else {
                continue;
            };
            if !self.seen.insert((key, Rc::as_ptr(fact))) {
                continue;
            }
            match (&fact.how, fact.rule) {
                (How::Part, Some(whole)) => {
                    self.parts.entry(whole).or_default().insert(key);
                }
                _ => {
                    self.wholes.insert(key);
                }
            }
            open.extend(fact.inputs());
            match &fact.how {
                How::Refuted { inside, .. } => self.trail(search, inside, inside.clashing()),
                How::Joined(join) => {
                    let keys = self.joined.entry(Rc::as_ptr(join)).or_default();
                    if !keys.contains(&key) {
                        keys.push(key);
                    }
                    open.extend(join.split.rule);
                    for arm in &join.arms {
                        let keys = match arm.clash {
                            Some(_) => arm.clashing(),
                            None => search.truth(arm, fact.form).1,
                        };
                        self.trail(search, arm, keys);
                    }
                }
                _ => {}
            }
        }
    }
}
