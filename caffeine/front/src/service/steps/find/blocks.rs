//! Write a split: what the arms share comes before the block, each arm
//! ends at the common goal or in `false`, and one line closes the block.
use super::form::{F, FALSE, Node};
use super::key::Key;
use super::page::{Arm, Block, Cite, Kind, Line, Row, Word, walk};
use super::plan::{End, Plan, Shape, Split};
use super::state::{Fact, How, Join, State};
use super::style::{Rules, Several};
use super::write::{Page, Writer};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// An arm before the block has its form.
struct Heading {
    guard: F,
    impossible: bool,
    page: Page,
}

impl Heading {
    fn case(self) -> Arm {
        Arm {
            guard: self.guard,
            word: Word::Case,
            rows: self.page.rows,
        }
    }
}

impl Writer<'_, '_, '_> {
    pub fn split(&mut self, state: &State, arms: &[Plan], split: &Split, goal: F, page: &mut Page) {
        self.facts(state, &split.known, page);
        for arm in arms {
            self.outer_of(state, arm, page);
        }
        let pages = self.arms(state, arms.len(), page, |writer, i, page| {
            writer.plan(&arms[i], page, false);
        });
        let heading = |(arm, page): (&Plan, Page)| Heading {
            guard: arm.state.guard.expect("an arm"),
            impossible: matches!(arm.end, End::Clash),
            page,
        };
        let arms = arms.iter().zip(pages).map(heading).collect();
        self.emit(arms, split, goal, page);
    }

    pub fn join(&mut self, state: &State, join: &Rc<Join>, page: &mut Page) {
        let forms = self.search.forms;
        let shared = self.used.joined(join).to_vec();
        let goals: Vec<_> = shared.iter().map(|&key| state.facts[key].form).collect();
        let goal = forms.all(&goals);
        self.facts(state, &join.split.known, page);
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
        let heading = |(arm, page): (&State, Page)| Heading {
            guard: arm.guard.expect("an arm"),
            impossible: arm.clash.is_some(),
            page,
        };
        let arms = join.arms.iter().zip(pages).map(heading).collect();
        self.emit(arms, &join.split, goal, page);
    }

    /// `if S { .. false by lnc(X) }`
    pub fn impossible(&mut self, state: &State, inside: &Rc<State>, page: &mut Page) {
        self.outer(state, inside, &inside.clashing(), page);
        let mut pages = self.arms(state, 1, page, |writer, _, page| {
            writer.contradiction(inside, page);
        });
        let dead = Heading {
            guard: inside.guard.expect("a case"),
            impossible: true,
            page: pages.remove(0),
        };
        page.rows.push(block(Shape::If, vec![dead.case()], false));
    }

    fn outer_of(&mut self, state: &State, plan: &Plan, page: &mut Page) {
        match &plan.end {
            End::Known(keys) => self.outer(state, &plan.state, keys, page),
            End::Clash => self.outer(state, &plan.state, &plan.state.clashing(), page),
            End::Split(arms, split) => {
                self.outer(state, &plan.state, &split.known, page);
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

    fn emit(&self, mut arms: Vec<Heading>, split: &Split, goal: F, page: &mut Page) {
        let claimed = self.search.style.several == Several::Claimed;
        let silent = |arm: &Heading| arm.page.silent && arm.page.rows.is_empty();
        let (any_silent, all_silent) = (arms.iter().any(silent), arms.iter().all(silent));
        if all_silent {
            return self.close(goal, vec![split.or], page);
        }
        if split.shape == Shape::If {
            // The living arm first, an impossible one last.
            arms.sort_by_key(|arm| arm.impossible);
        }
        if claimed && !nothing_alive(&arms) {
            let arms = self.cases(arms, split, goal);
            page.rows.push(block(split.shape, arms, true));
            let cites = vec![Cite::Cases, Cite::Fact(split.or)];
            let line = Line::new(goal, cites, Kind::Close);
            return page.rows.push(Row::Line(line));
        }
        let live: Vec<_> = arms.iter().filter(|arm| !arm.impossible).collect();
        let live: Vec<_> = live.into_iter().map(|arm| arm.guard).collect();
        if any_silent {
            for arm in arms.into_iter().filter(|arm| !silent(arm)) {
                page.rows.push(block(Shape::If, vec![arm.case()], false));
            }
            return self.close(goal, vec![split.or], page);
        }
        if nothing_alive(&arms) {
            let dead = arms.pop().expect("an arm");
            let gone = self.search.forms.implies(dead.guard, FALSE);
            page.rows.push(block(Shape::If, vec![dead.case()], false));
            return self.close(goal, vec![gone, split.or], page);
        }
        let arms = arms.into_iter().map(Heading::case).collect();
        page.rows.push(block(split.shape, arms, false));
        let mut cites = vec![split.or];
        if let [only] = live[..] {
            cites.insert(0, only);
        }
        self.close(goal, cites, page);
    }

    /// The arms as one list. The second of two that leave no case out is
    /// an `else`. If it only holds cases for the same goal, they come up
    /// into the list.
    fn cases(&self, arms: Vec<Heading>, split: &Split, goal: F) -> Vec<Arm> {
        let mut arms: Vec<_> = arms.into_iter().map(Heading::case).collect();
        if split.shape != Shape::If {
            return arms;
        }
        if self.search.style.ladder && self.inner(&arms[0], goal) && !self.inner(&arms[1], goal) {
            arms.swap(0, 1);
        }
        let mut last = arms.pop().expect("an else");
        if !(self.search.style.ladder && self.inner(&last, goal)) {
            last.word = Word::Else;
            arms.push(last);
            return arms;
        }
        let Row::Block(inner) = last.rows.swap_remove(0) else {
            unreachable!("the cases come first")
        };
        let below = |arm: Arm| Arm {
            word: match arm.word {
                Word::Case => Word::Below,
                word => word,
            },
            ..arm
        };
        arms.extend(inner.arms.into_iter().map(below));
        arms
    }

    /// Whether an arm holds cases for this goal and nothing else.
    fn inner(&self, arm: &Arm, goal: F) -> bool {
        match arm.rows.as_slice() {
            [Row::Block(block), Row::Line(line)] => {
                block.claimed && self.search.forms.same(line.form, goal)
            }
            _ => false,
        }
    }
}

fn block(shape: Shape, arms: Vec<Arm>, claimed: bool) -> Row {
    Row::Block(Block {
        shape,
        arms,
        claimed,
    })
}

/// Whether the living one of two arms has nothing to say.
fn nothing_alive(arms: &[Heading]) -> bool {
    matches!(arms, [live, dead] if live.page.rows.is_empty() && !live.impossible && dead.impossible)
}
