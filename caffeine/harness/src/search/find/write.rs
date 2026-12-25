//! Put a plan into reading order. Each fact comes after what it rests on
//! and only once, and only what the goal rests on is written.
use super::Search;
use super::form::{F, FALSE, Node};
use super::key::Key;
use super::page::{Cite, Kind, Line, Row, price};
use super::plan::{End, Plan};
use super::state::{Fact, How, State};
use super::style::Impossible;
use super::used::Used;
use std::collections::BTreeSet;

/// The rows of one place. `silent` means that a line was left out, since
/// the page already says it.
#[derive(Default)]
pub(super) struct Page {
    pub rows: Vec<Row>,
    pub silent: bool,
}

pub(super) struct Writer<'w, 's, 'a> {
    pub search: &'w Search<'s, 'a>,
    pub done: BTreeSet<Key>,
    /// What is had without a line of its own.
    pub silent: BTreeSet<Key>,
    pub used: Used,
}

pub(super) fn price_of(search: &Search, plan: &Plan) -> f64 {
    let mut page = Page::default();
    Writer::new(search, plan, BTreeSet::new()).plan(plan, &mut page, false);
    price(search.forms, &page.rows, 0)
}

impl<'w, 's, 'a> Writer<'w, 's, 'a> {
    pub fn new(search: &'w Search<'s, 'a>, plan: &Plan, done: BTreeSet<Key>) -> Self {
        let used = Used::by(search, plan);
        let silent = BTreeSet::new();
        Self {
            search,
            done,
            silent,
            used,
        }
    }

    pub(super) fn all(&self, state: &State, keys: &[Key]) -> F {
        let forms = self.search.forms;
        // `S implies false` on the page is cited as `not S`.
        let cited = |&key: &Key| match forms.node(state.facts[key].form) {
            _ if matches!(state.facts[key].how, How::Data) => {
                self.all(state, &state.facts[key].from)
            }
            Node::Implies(case, FALSE) => forms.denied(case),
            _ => state.facts[key].form,
        };
        forms.all(&keys.iter().map(cited).collect::<Vec<_>>())
    }

    pub fn put(&self, page: &mut Page, state: &State, line: Line, from: &[Key]) {
        let mut line = line;
        line.from = from.iter().map(|&key| state.facts[key].form).collect();
        page.rows.push(Row::Line(line));
    }

    /// A rule, or a part of one: it waits until the line that uses it.
    fn is_rule(&self, state: &State, key: Key) -> bool {
        let fact = &state.facts[key];
        let fact = match (&fact.how, fact.rule) {
            (How::Part, Some(whole)) => &state.facts[whole],
            _ => fact,
        };
        matches!(fact.how, How::Given(_) | How::Had { .. })
    }

    pub fn facts(&mut self, state: &State, keys: &[Key], page: &mut Page) {
        for &key in keys {
            self.fact(state, key, page);
        }
    }

    pub(super) fn derived(&mut self, state: &State, keys: &[Key], page: &mut Page) {
        for &key in keys {
            if !self.is_rule(state, key) {
                self.fact(state, key, page);
            }
        }
    }

    pub fn fact(&mut self, state: &State, key: Key, page: &mut Page) {
        if self.done.contains(&key) {
            return;
        }
        let fact = state.facts[key].clone();
        for input in fact.inputs() {
            // What gives a value the form in which a rule speaks of it.
            if let How::Given(_) = state.facts[input].how {
                let from = state.facts[input].from.clone();
                self.facts(state, &from, page);
            }
        }
        match &fact.how {
            How::Supposed | How::Had { .. } => return,
            How::Given(rule) => {
                self.facts(state, &fact.from, page);
                self.done.insert(key);
                let goal = self
                    .search
                    .goal
                    .filter(|&f| self.search.forms.key(f) == key);
                let form = goal.unwrap_or(fact.form);
                let line = Line::new(form, vec![Cite::Rule(rule.clone())], Kind::Rule);
                return self.put(page, state, line, &fact.from);
            }
            How::Part => {
                self.fact(state, fact.rule.expect("the whole"), page);
                self.done.insert(key);
                return;
            }
            How::Data => {
                self.facts(state, &fact.from, page);
                self.done.insert(key);
                return;
            }
            How::Joined { join, .. } => return self.join(state, join, page),
            How::Forwards if self.is_row(state, &fact) => {
                self.rule_for(state, &fact, page);
                self.done.insert(key);
                self.silent.insert(key);
                page.silent = true;
                return;
            }
            How::Refuted { inside, .. } if self.search.style.impossible == Impossible::Block => {
                // The block may say the same fact for itself.
                self.impossible(state, inside, page);
                self.done.insert(key);
                return;
            }
            _ => {}
        }
        let form = self.kept(state, key, fact.form);
        let (kind, mut cites) = self.reason(state, &fact, page);
        self.done.insert(key);
        let rules = match &fact.how {
            How::Cover { rules, .. } | How::Refuted { rules, .. } => rules.as_slice(),
            _ => fact.rule.as_slice(),
        };
        for &rule in rules {
            if let How::Given(rule) = &state.facts[rule].how {
                cites.push(Cite::Rule(rule.clone()));
            }
        }
        cites.extend(rules.iter().map(|&rule| Cite::Fact(state.facts[rule].form)));
        self.put(page, state, Line::new(form, cites, kind), &fact.from);
    }

    /// With `S implies R` on the page, supposing S already puts R there.
    /// A finished arm for this very case has the line too.
    fn is_row(&self, state: &State, fact: &Fact) -> bool {
        let forms = self.search.forms;
        let key = fact.rule.expect("a rule");
        let rule = &state.facts[key];
        if fact.level != state.level {
            return false;
        }
        if let How::Had { arm: true, .. } = rule.how {
            let supposed = |&key: &Key| matches!(state.facts[key].how, How::Supposed);
            return state.guard.is_some() && fact.from.iter().all(supposed);
        }
        let stated = self.done.contains(&key)
            || matches!(rule.how, How::Had { .. })
            || !self.search.cited(state, key, &fact.how);
        let form = self.as_used(state, fact).unwrap_or(rule.form);
        match forms.node(forms.plain(form)) {
            Node::Implies(case, tail) => {
                stated && state.opened.contains(&forms.key(case)) && forms.same(tail, fact.form)
            }
            _ => false,
        }
    }

    /// Of an "and" that is only read part by part, write the parts used.
    pub(super) fn kept(&self, state: &State, key: Key, form: F) -> F {
        let (Node::And(parts), Some(used)) =
            (self.search.forms.node(form), self.used.parts.get(&key))
        else {
            return form;
        };
        let whole = |key: Key| {
            let mut rows = state.facts.iter();
            rows.any(|(other, fact)| self.used.wholes.contains(other) && fact.from.contains(&key))
        };
        let forms = self.search.forms;
        let kept = parts.iter().copied();
        let kept: Vec<_> = kept.filter(|&f| used.contains(&forms.key(f))).collect();
        if kept.is_empty() || !self.used.wholes.contains(&key) || whole(key) {
            return form;
        }
        forms.all(&kept)
    }

    /// Say the goal, unless the page or `close` already does.
    pub fn finish(&mut self, state: &State, goal: F, keys: &[Key], page: &mut Page, last: bool) {
        let before = page.rows.len();
        self.facts(state, keys, page);
        let forms = self.search.forms;
        let key = forms.key(goal);
        // A block lifts only what every case says for itself.
        let shares = self.search.style.lifts() && !last && state.guard.is_some();
        if shares && page.silent {
            return self.say_all(state, goal, keys, page);
        }
        let said = page.rows.last().and_then(Row::says);
        if said.is_some_and(|form| forms.key(form) == key)
            || keys.contains(&key) && page.silent && page.rows.len() == before
        {
            return;
        }
        let parts = forms.parts(goal);
        if parts.len() > 1 && parts.iter().all(|&f| keys.contains(&forms.key(f))) {
            return;
        }
        if let Some(fact) = state.facts.get(key).filter(|_| keys.contains(&key)) {
            // An impossible case leaves its denial behind.
            if let How::Refuted { .. } = fact.how {
                return;
            }
            let there = matches!(fact.how, How::Supposed | How::Part | How::Had { .. })
                || self.silent.contains(&key);
            if there && (forms.sides(goal).is_none() || fact.form == goal) {
                return;
            }
        }
        let read_off = |&f: &F| self.read_off(state, f);
        if last && !self.search.style.restated_goal && parts.iter().all(read_off) {
            return;
        }
        let mut cites = vec![Cite::Fact(self.all(state, keys))];
        cites.extend(keys.iter().map(|&key| Cite::Fact(state.facts[key].form)));
        if keys.is_empty() {
            cites = vec![Cite::Fact(forms.either(goal))];
        }
        self.put(page, state, Line::new(goal, cites, Kind::Goal), keys);
    }

    /// Say each part of the goal that is only had without a line.
    fn say_all(&self, state: &State, goal: F, keys: &[Key], page: &mut Page) {
        let forms = self.search.forms;
        let said = |page: &Page, key| {
            let mut said = page.rows.iter().filter_map(Row::says);
            said.any(|form| forms.key(form) == key)
        };
        for &part in forms.parts(goal).iter() {
            let key = forms.key(part);
            let fact = state.facts.get(key).filter(|_| self.silent.contains(&key));
            if said(page, key) || fact.is_none() && state.facts.has(key) {
                continue;
            }
            let from = fact.map_or(keys, |fact| fact.from.as_slice());
            let mut cites = vec![Cite::Fact(self.all(state, from))];
            let rule = fact.and_then(|fact| fact.rule);
            cites.extend(rule.map(|key| Cite::Fact(state.facts[key].form)));
            self.put(page, state, Line::new(part, cites, Kind::Goal), from);
        }
    }

    fn read_off(&self, state: &State, f: F) -> bool {
        let forms = self.search.forms;
        let side = |&f: &F| self.read_off(state, f);
        forms.fixed(f) == Some(true)
            || state.facts.has(forms.key(f))
            || matches!(forms.node(f), Node::Or(sides) if sides.iter().any(side))
    }

    /// `last` is the end of the proof itself, right before `close`.
    pub fn plan(&mut self, plan: &Plan, page: &mut Page, last: bool) {
        let state = &plan.state;
        match &plan.end {
            End::Known(keys) => self.finish(state, plan.goal, keys, page, last),
            End::Clash if last || state.guard.is_none() => {
                let keys = state.clashing();
                let goal = self.search.forms.key(plan.goal);
                if keys.contains(&goal) {
                    return self.finish(state, plan.goal, &[goal], page, last);
                }
                self.facts(state, &keys, page);
                let form = state.facts[keys[0]].form;
                // Everything follows from a row that says `false`.
                if form == FALSE {
                    return;
                }
                let on = match self.search.forms.node(form) {
                    Node::Not(inner) => inner,
                    _ => form,
                };
                let cites = vec![Cite::Clash(on), Cite::Fact(form), Cite::Fact(on)];
                self.put(page, state, Line::new(plan.goal, cites, Kind::Goal), &keys);
            }
            End::Clash => self.contradiction(state, page),
            End::Split(arms, split) => self.split(state, arms, split, plan.goal, page),
        }
    }
}
