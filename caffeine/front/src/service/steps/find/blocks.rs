//! Write a split: what the arms share comes before the block, each arm
//! ends at the common goal or in `false`, and one line closes the block.
use super::form::{F, FALSE, Node};
use super::key::Key;
use super::page::{Block, Cite, Kind, Line, Row, walk};
use super::plan::{End, Plan, Shape, Split};
use super::state::{Fact, How, Join, State};
use super::style::{Rules, Several};
use super::write::{Page, Writer};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The guard of an arm, and whether the case is impossible.
type Heading = (F, bool);

impl Writer<'_, '_, '_> {
    pub fn split(&mut self, state: &State, arms: &[Plan], split: &Split, goal: F, page: &mut Page) {
        self.facts(state, split.rule.as_slice(), page);
        for arm in arms {
            self.outer_of(state, arm, page);
        }
        let pages = self.arms(state, arms.len(), page, |writer, i, page| {
            writer.plan(&arms[i], page, false);
        });
        let heading = |arm: &Plan| {
            let impossible = matches!(arm.end, End::Clash);
            (arm.state.guard.expect("an arm"), impossible)
        };
        let headings = arms.iter().map(heading).collect();
        self.emit(headings, pages, split, goal, page);
    }

    pub fn join(&mut self, state: &State, join: &Rc<Join>, page: &mut Page) {
        let forms = self.search.forms;
        let shared = self.used.joined(join).to_vec();
        let goals: Vec<_> = shared.iter().map(|&key| state.facts[key].form).collect();
        let goal = forms.all(&goals);
        self.facts(state, join.split.rule.as_slice(), page);
        let needs = |arm: &State| match arm.clash {
            Some(_) => arm.clashing(),
            None => self.search.truth(arm, goal).1,
        };
        let needs: Vec<_> = join.arms.iter().map(needs).collect();
        for (arm, keys) in join.arms.iter().zip(&needs) {
            self.outer(state, arm, keys, page);
        }
        let pages = self.arms(state, join.arms.len(), page, |writer, i, page| {
            let arm = &join.arms[i];
            match arm.clash {
                Some(_) => writer.contradiction(arm, page),
                None => writer.finish(arm, goal, &needs[i], page, false),
            }
        });
        self.done.extend(shared);
        let heading = |arm: &State| (arm.guard.expect("an arm"), arm.clash.is_some());
        let headings = join.arms.iter().map(heading).collect();
        self.emit(headings, pages, &join.split, goal, page);
    }

    /// `if S { .. false by lnc(X) }`
    pub fn impossible(&mut self, state: &State, inside: &Rc<State>, page: &mut Page) {
        self.outer(state, inside, &inside.clashing(), page);
        let mut pages = self.arms(state, 1, page, |writer, _, page| {
            writer.contradiction(inside, page);
        });
        page.rows.push(Row::Block(Block {
            shape: Shape::If,
            arms: vec![(inside.guard.expect("a case"), pages.remove(0).rows)],
            cases: None,
        }));
    }

    fn outer_of(&mut self, state: &State, plan: &Plan, page: &mut Page) {
        match &plan.end {
            End::Known(keys) => self.outer(state, &plan.state, keys, page),
            End::Clash => self.outer(state, &plan.state, &plan.state.clashing(), page),
            End::Split(arms, split) => {
                self.outer(state, &plan.state, split.rule.as_slice(), page);
                for arm in arms {
                    self.outer_of(state, arm, page);
                }
            }
        }
    }

    /// Derived facts that do not depend on the case go before the block.
    fn outer(&mut self, state: &State, arm: &State, keys: &[Key], page: &mut Page) {
        let mut open = keys.to_vec();
        let mut seen = BTreeSet::new();
        let plain =
            |fact: &Fact| matches!(fact.how, How::Given(_) | How::Supposed | How::Had { .. });
        while let Some(key) = open.pop() {
            let Some(fact) = arm.facts.get(key).filter(|_| seen.insert(key)) else {
                continue;
            };
            let whole = match (&fact.how, fact.rule) {
                (How::Part, Some(whole)) => &arm.facts[whole],
                _ => fact,
            };
            if fact.level <= state.level && !plain(whole) {
                self.fact(state, key, page);
                continue;
            }
            open.extend(fact.inputs());
        }
    }

    /// Write each arm by itself. A rule that two arms state, and any
    /// "iff", is stated once before the block, and the arms are redone.
    fn arms(
        &mut self,
        state: &State,
        count: usize,
        page: &mut Page,
        write: impl Fn(&mut Self, usize, &mut Page),
    ) -> Vec<Page> {
        let forms = self.search.forms;
        let mut hoisted = BTreeSet::new();
        let first = self.search.style.rules == Rules::First;
        let silent = self.silent.clone();
        loop {
            let before = self.done.clone();
            let mut pages = vec![];
            let mut uses: BTreeMap<Key, usize> = BTreeMap::new();
            let mut order = vec![];
            for i in 0..count {
                self.done = before.clone();
                self.silent = silent.clone();
                let mut arm = Page::default();
                write(self, i, &mut arm);
                let mut stated = BTreeSet::new();
                walk(&arm.rows, &mut |row| {
                    let line = row.line();
                    let key = match line.map(|line| (line.kind, &line.cites[0])) {
                        Some((Kind::Rule | Kind::Turned, _)) => line.map(|l| forms.key(l.form)),
                        Some((_, Cite::Rule(rule))) if first => {
                            Some(forms.key(self.search.needed(rule.form)))
                        }
                        _ => None,
                    };
                    if let Some(key) = key.filter(|&key| stated.insert(key)) {
                        *uses.entry(key).or_default() += 1;
                        order.push(key);
                    }
                });
                pages.push(arm);
            }
            self.done = before;
            self.silent = silent.clone();
            let iff = |key: Key| {
                let fact = state.facts.get(key);
                fact.is_some_and(|fact| matches!(forms.node(fact.form), Node::Iff(..)))
            };
            let shared = |key: &Key| {
                state.facts.has(*key) && !hoisted.contains(key) && (uses[key] > 1 || iff(*key))
            };
            let shared: Vec<_> = order.into_iter().filter(shared).collect();
            if shared.is_empty() {
                return pages;
            }
            self.facts(state, &shared, page);
            hoisted.extend(shared);
        }
    }

    pub fn contradiction(&mut self, state: &State, page: &mut Page) {
        let keys = state.clashing();
        let forms = self.search.forms;
        let falsum = |cites: Vec<F>| {
            let cites = cites.into_iter().map(Cite::Fact).collect();
            Line::new(FALSE, cites, Kind::Goal)
        };
        if keys[0].abs() == 1 {
            let fact = state.facts[keys[0]].clone();
            self.facts(state, fact.rule.as_slice(), page);
            self.facts(state, &fact.from, page);
            let from: Vec<_> = fact.from.iter().map(|&key| state.facts[key].form).collect();
            let mut cites = vec![];
            if !from.is_empty() {
                cites.push(forms.all(&from));
            }
            cites.extend(fact.rule.map(|key| state.facts[key].form));
            if cites.is_empty() {
                return self.fact(state, keys[0], page);
            }
            return self.put(page, state, falsum(cites), &fact.from);
        }
        // Under `not Ada`, name the readable "Ada and Bo" that cannot be.
        for (part, other) in [(keys[0], keys[1]), (keys[1], keys[0])] {
            let (how, whole) = (&state.facts[part].how, state.facts[part].rule);
            if let (How::Part, Some(whole)) = (how, whole)
                && let fact = state.facts[whole].clone()
                && fact.level == state.level
                && matches!(fact.how, How::Forwards)
                && matches!(
                    self.kind_of(state, other),
                    How::Supposed | How::Given(_) | How::Had { .. }
                )
            {
                self.facts(state, &fact.from, page);
                self.facts(state, fact.rule.as_slice(), page);
                self.fact(state, other, page);
                let rule = fact.rule.map(|key| state.facts[key].form);
                let cites = [Some(fact.form), rule].into_iter().flatten().collect();
                return self.put(page, state, falsum(cites), &fact.from);
            }
        }
        let mut order = keys.clone();
        order.sort_by(|a, b| state.facts[*a].cost.total_cmp(&state.facts[*b].cost));
        self.facts(state, &order, page);
        let sides: Vec<_> = keys.iter().map(|&key| state.facts[key].form).collect();
        let denied = matches!(forms.node(sides[0]), Node::Not(_));
        let mut line = falsum(sides.clone());
        line.cites
            .insert(0, Cite::Clash(sides[usize::from(denied)]));
        self.put(page, state, line, &keys);
    }

    fn kind_of<'f>(&self, state: &'f State, key: Key) -> &'f How {
        &state.facts[key].how
    }

    fn close(&self, goal: F, cites: Vec<F>, page: &mut Page) {
        let cites = cites.into_iter().map(Cite::Fact).collect();
        let line = Line::new(goal, cites, Kind::Close);
        page.rows.push(Row::Line(line));
    }

    fn emit(
        &self,
        headings: Vec<Heading>,
        pages: Vec<Page>,
        split: &Split,
        goal: F,
        page: &mut Page,
    ) {
        let forms = self.search.forms;
        let silent = pages.iter().any(|page| page.silent && page.rows.is_empty());
        let mut arms: Vec<_> = headings.into_iter().zip(pages).collect();
        if split.shape == Shape::If {
            // The living arm first, an impossible one last.
            arms.sort_by_key(|((_, impossible), _)| *impossible);
        }
        let block = |shape, arms, cases| Row::Block(Block { shape, arms, cases });
        if silent {
            for ((guard, _), arm) in arms {
                if !arm.rows.is_empty() {
                    page.rows
                        .push(block(Shape::If, vec![(guard, arm.rows)], None));
                }
            }
            return self.close(goal, vec![split.or], page);
        }
        let live: Vec<_> = arms.iter().filter(|((_, dead), _)| !dead).collect();
        let live: Vec<F> = live.into_iter().map(|((guard, _), _)| *guard).collect();
        let all_live = live.len() == arms.len();
        let mut arms: Vec<_> = arms.into_iter().map(|((g, _), p)| (g, p.rows)).collect();
        if split.shape == Shape::If
            && all_live
            && self.ladders()
            && let Some(cases) = self.ladder(&arms, goal)
        {
            let (_, mut inner) = arms.pop().expect("an else");
            let Row::Block(rest) = inner.remove(0) else {
                unreachable!("a ladder starts with a block")
            };
            arms.extend(rest.arms);
            page.rows
                .push(block(Shape::Ladder, arms, Some(cases.clone())));
            return self.close(goal, vec![forms.any(&cases)], page);
        }
        if split.shape == Shape::If && arms.len() == 2 && arms[0].1.is_empty() && !all_live {
            // Nothing to say in the living arm.
            let (dead, rows) = arms.pop().expect("an arm");
            page.rows.push(block(Shape::If, vec![(dead, rows)], None));
            return self.close(goal, vec![forms.implies(dead, FALSE), split.or], page);
        }
        let cases = (split.shape == Shape::If && all_live).then(|| live.clone());
        page.rows.push(block(split.shape, arms, cases));
        let mut cites = vec![split.or];
        if let [only] = live[..] {
            cites.insert(0, only);
        }
        self.close(goal, cites, page);
    }

    fn ladders(&self) -> bool {
        let style = &self.search.style;
        style.ladder && style.several == Several::Claimed
    }

    /// The cases of an `else` that only holds another split with the same
    /// goal, seen as one list.
    fn ladder(&self, arms: &[(F, Vec<Row>)], goal: F) -> Option<Vec<F>> {
        let forms = self.search.forms;
        let [(first, rows), (rest, inner)] = arms else {
            return None;
        };
        let [Row::Block(block), Row::Line(line)] = inner.as_slice() else {
            return None;
        };
        let nested = rows.iter().any(|row| matches!(row, Row::Block(_)));
        if nested || line.kind != Kind::Close || !forms.same(line.form, goal) {
            return None;
        }
        let mut cases = vec![*first];
        cases.extend(
            block
                .cases
                .as_ref()?
                .iter()
                .map(|&f| forms.all(&[*rest, f])),
        );
        Some(cases)
    }
}
