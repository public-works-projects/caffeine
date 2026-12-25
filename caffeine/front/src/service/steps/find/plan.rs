//! Close a goal from what is known, or split into cases. Among splits
//! that work, the one that reads best is kept.
use super::cases::Needs;
use super::form::{F, Node};
use super::key::Key;
use super::state::{Fact, How, Join, State};
use super::write::price_of;
use super::{Search, Stop};
use std::collections::VecDeque;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shape {
    If,
    Cases,
}

#[derive(Clone)]
pub(super) struct Split {
    /// The known "or"s that say the cases are all. None are needed for
    /// some A and `not A`.
    pub known: Vec<Key>,
    pub or: F,
    pub shape: Shape,
}

pub(super) enum End {
    Known(Vec<Key>),
    Clash,
    Split(Vec<Plan>, Split),
}

pub(super) struct Plan {
    pub state: State,
    pub goal: F,
    pub end: End,
}

/// One goal left after opening: what to suppose, and what to show then.
pub(super) enum Leaf {
    Goal {
        suppose: Vec<F>,
        goal: F,
    },
    /// `A iff C` from written `iff`s that link A to C.
    Chain {
        goal: F,
        links: Vec<F>,
    },
}

impl Search<'_, '_> {
    /// Everything that needs no split.
    fn close(&self, state: &mut State, goal: F) -> Result<(), Stop> {
        loop {
            self.saturate(state)?;
            if state.clash.is_some() || self.holds(state, goal) {
                return Ok(());
            }
            let moved = self.style.flat_cases && self.cover(state, goal)?
                || self.rewrite(state)?
                || self.refute(state, goal)?
                || self.swap(state, true)?;
            if !moved {
                return Ok(());
            }
        }
    }

    fn prove(&self, mut state: State, goal: F, depth: usize) -> Result<Option<Plan>, Stop> {
        self.close(&mut state, goal)?;
        if state.clash.is_some() {
            let end = End::Clash;
            return Ok(Some(Plan { state, goal, end }));
        }
        if let (Some(true), keys) = self.truth(&state, goal) {
            let end = End::Known(keys);
            return Ok(Some(Plan { state, goal, end }));
        }
        if depth == 0 {
            return Ok(None);
        }
        let mut best: Option<(f64, Plan)> = None;
        let mut offer = |plan: Plan| {
            let price = price_of(self, &plan);
            if best.as_ref().is_none_or(|(least, _)| price < *least) {
                best = Some((price, plan));
            }
        };
        for (sides, split) in self.splits(&state, goal)? {
            if let Some(arms) = self.arms(&state, &sides, goal, depth - 1)? {
                offer(Plan {
                    state: state.clone(),
                    goal,
                    end: End::Split(arms, split.clone()),
                });
            }
            if self.style.joined_arms
                && let Some(plan) = self.joined(&state, goal, &sides, split, depth - 1)?
            {
                offer(plan);
            }
        }
        Ok(best.map(|(_, plan)| plan))
    }

    fn arms(
        &self,
        state: &State,
        sides: &[F],
        goal: F,
        depth: usize,
    ) -> Result<Option<Vec<Plan>>, Stop> {
        let mut arms = vec![];
        for &side in sides {
            match self.prove(self.under(state, side)?, goal, depth)? {
                Some(plan) => arms.push(plan),
                None => return Ok(None),
            }
        }
        Ok(Some(arms))
    }

    /// Stop the arms at facts they share, and go on once after the block.
    fn joined(
        &self,
        state: &State,
        goal: F,
        sides: &[F],
        split: Split,
        depth: usize,
    ) -> Result<Option<Plan>, Stop> {
        let mut arms = vec![];
        for &side in sides {
            let mut arm = self.under(state, side)?;
            self.close(&mut arm, goal)?;
            arms.push(arm);
        }
        let live: Vec<_> = arms.iter().filter(|arm| arm.clash.is_none()).collect();
        if live.len() < 2 {
            return Ok(None);
        }
        let mut shared = vec![];
        for &f in &self.wanted {
            if self.unknown(state, f) && live.iter().all(|arm| self.holds(arm, f)) {
                let costs = live.iter().map(|arm| arm.cost(&self.truth(arm, f).1));
                shared.push((costs.fold(0.0, f64::max), f));
            }
        }
        shared.sort_by(|a, b| a.0.total_cmp(&b.0));
        if shared.is_empty() || matches!(shared[..], [(_, only)] if only == goal) {
            return Ok(None);
        }
        let mut after = state.clone();
        let join = Rc::new(Join { arms, split });
        for (i, &(_, f)) in shared.iter().enumerate() {
            if !self.unknown(&after, f) || after.clash.is_some() {
                continue;
            }
            if f == goal && i == 0 {
                return Ok(None);
            }
            let mut needs = Needs::default();
            for arm in &join.arms {
                let keys = match arm.clash {
                    Some(_) => arm.clashing(),
                    None => self.truth(arm, f).1,
                };
                self.needs(arm, &keys, state.level, &mut needs);
            }
            let needs = [join.split.known.clone(), needs.rules, needs.facts].concat();
            let join = join.clone();
            let how = How::Joined { join, needs };
            self.add(&mut after, Fact::new(f, how, None, vec![], 4.0));
            self.saturate(&mut after)?;
        }
        self.prove(after, goal, depth)
    }

    fn splits(&self, state: &State, goal: F) -> Result<Vec<(Vec<F>, Split)>, Stop> {
        let mut found = vec![];
        for (key, sides) in self.open_ors(state) {
            if sides.iter().all(|&side| self.unknown(state, side)) {
                let split = Split {
                    known: vec![key],
                    or: self.forms.any(&sides),
                    shape: Shape::Cases,
                };
                found.push((sides.to_vec(), split));
            }
        }
        // Where one "or" says it, or none has to, the splits here do too.
        if self.style.covering_cases
            && let Some((rules, ors)) = self.covering(state, goal)?
            && !ors.is_empty()
            && rules.iter().any(|&(case, _)| !self.forms.is_atom(case))
        {
            let sides: Vec<_> = rules.iter().map(|&(case, _)| case).collect();
            let split = Split {
                known: ors.iter().map(|&(key, _)| key).collect(),
                or: self.forms.any(&sides),
                shape: Shape::Cases,
            };
            found.push((sides, split));
        }
        let mut seen = vec![];
        for &f in &self.wanted {
            for atom in self.forms.atoms(f) {
                if seen.contains(&atom)
                    || !self.unknown(state, atom)
                    || self.forms.key(atom).abs() == self.banned.get()
                {
                    continue;
                }
                seen.push(atom);
                let split = Split {
                    known: vec![],
                    or: self.forms.either(atom),
                    shape: Shape::If,
                };
                found.push((vec![atom, self.forms.not(atom)], split));
            }
        }
        Ok(found)
    }

    /// Prove one leaf at the least depth that works. A split on the goal
    /// itself is a proof by contradiction in disguise, so it comes last.
    pub fn leaf(
        &self,
        root: &State,
        suppose: &[F],
        goal: F,
        deepest: usize,
    ) -> Result<Option<Plan>, Stop> {
        for banned in [self.forms.key(goal).abs(), 0] {
            self.banned.set(banned);
            for depth in 0..=deepest {
                let mut state = root.clone();
                state.level += usize::from(!suppose.is_empty());
                for &f in suppose {
                    self.suppose(&mut state, f);
                }
                if let Some(plan) = self.prove(state, goal, depth)? {
                    return Ok(Some(plan));
                }
            }
        }
        Ok(None)
    }

    /// Open a goal: the parts of an "and" that are implications, the
    /// conditions of an implication, both directions of an "iff".
    pub fn leaves(&self, root: &State, goal: F) -> Vec<Leaf> {
        let mut found = vec![];
        self.open(root, goal, &mut vec![], &mut vec![], &mut found);
        // What is true by form is no work, unless it is all there is.
        let idle = |leaf: &Leaf| match leaf {
            Leaf::Goal { suppose, goal } => {
                let whole = self.forms.implies(self.forms.all(suppose), *goal);
                self.forms.fixed(whole) == Some(true)
            }
            Leaf::Chain { .. } => false,
        };
        if !found.iter().all(idle) {
            found.retain(|leaf| !idle(leaf));
        }
        found
    }

    fn open(
        &self,
        root: &State,
        goal: F,
        above: &mut Vec<F>,
        seen: &mut Vec<Key>,
        found: &mut Vec<Leaf>,
    ) {
        let forms = self.forms;
        let relation = |f| matches!(forms.node(f), Node::Implies(..) | Node::Iff(..));
        match forms.node(goal) {
            Node::And(parts) if parts.iter().any(|&f| relation(f)) => {
                for &part in parts.iter() {
                    self.open(root, part, above, seen, found);
                }
            }
            Node::Implies(a, b) => {
                above.push(a);
                self.open(root, b, above, seen, found);
                above.pop();
            }
            Node::Iff(a, b) if forms.fixed(goal).is_none() => {
                if above.is_empty()
                    && let Some(links) = self.chain(root, goal, a, b)
                {
                    return found.push(Leaf::Chain { goal, links });
                }
                for (a, b) in [(a, b), (b, a)] {
                    above.push(a);
                    self.open(root, b, above, seen, found);
                    above.pop();
                }
            }
            _ => {
                // The same implication in another order is one goal.
                let whole = forms.key(forms.implies(forms.all(above), goal));
                if !seen.contains(&whole) {
                    seen.push(whole);
                    let suppose = above.clone();
                    found.push(Leaf::Goal { suppose, goal });
                }
            }
        }
    }

    fn chain(&self, root: &State, goal: F, a: F, b: F) -> Option<Vec<F>> {
        let key = |f| self.forms.key(f).abs();
        let mut links = vec![];
        for (_, fact) in root.facts.iter() {
            if let Node::Iff(a, b) = self.forms.node(fact.form) {
                links.push((fact.form, key(a), key(b)));
            }
        }
        let mut seen = vec![key(a)];
        let mut open = VecDeque::from([(key(a), vec![])]);
        while let Some((at, path)) = open.pop_front() {
            if at == key(b) {
                let linked = !path.is_empty() && self.forms.follows(&path, goal);
                return linked.then_some(path);
            }
            for &(link, x, y) in &links {
                for (x, y) in [(x, y), (y, x)] {
                    if x == at && !seen.contains(&y) {
                        seen.push(y);
                        open.push_back((y, [path.as_slice(), &[link]].concat()));
                    }
                }
            }
        }
        None
    }
}
