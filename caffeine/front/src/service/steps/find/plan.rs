//! Close a goal from what is known, or split into cases. Among splits
//! that work, the one that reads best is kept.
use super::cases::Needs;
use super::form::{F, Node, T};
use super::key::Key;
use super::state::{Fact, How, Join, State};
use super::used::Used;
use super::write::price_of;
use super::{Search, Stop};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shape {
    If,
    Cases,
    /// The forms of this value.
    Match(T),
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

/// Work spent on a better plan once there is one, at the last depth.
const SETTLE: usize = 4000;

/// Work spent on a better plan than to open every value.
const BETTER: usize = 20_000;

/// The plan that reads best so far.
#[derive(Default)]
struct Best {
    price: f64,
    plan: Option<Plan>,
}

impl Best {
    fn offer(&mut self, search: &Search, plan: Plan) {
        let price = price_of(search, &plan);
        // Of two that cost the same, the one without cases at its end goes on
        // once after a block.
        let last = matches!(plan.end, End::Split(..));
        let same = !last && price <= self.price + 1e-9;
        if self.plan.is_none() || same || price < self.price {
            (self.price, self.plan) = (price, Some(plan));
        }
    }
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
                || self.refute(state, goal)?;
            if !moved {
                return Ok(());
            }
        }
    }

    /// How a goal is reached without a split, if it is.
    fn ended(&self, state: &mut State, goal: F) -> Result<Option<End>, Stop> {
        self.close(state, goal)?;
        Ok(self.end_here(state, goal))
    }

    fn end_here(&self, state: &State, goal: F) -> Option<End> {
        let known = match self.truth(state, goal) {
            (Some(true), keys) => Some(keys),
            _ => self.narrower(state, goal).map(|key| vec![key]),
        };
        // A goal that is there needs no clash.
        let clash = state.cost(&state.clashing());
        match known {
            Some(keys) if state.clash.is_none() || state.cost(&keys) <= clash => {
                Some(End::Known(keys))
            }
            _ => state.clash.map(|_| End::Clash),
        }
    }

    /// Open one value after another, those of the goal first, each before
    /// its parts. One more case never loses a proof, so no order is tried
    /// twice.
    fn by_forms(&self, mut state: State, goal: F) -> Result<Option<Plan>, Stop> {
        // To refute cases is dear, and mostly idle while a form is open.
        self.saturate(&mut state)?;
        if let Some(end) = self.end_here(&state, goal) {
            return Ok(Some(Plan { state, goal, end }));
        }
        let Some((sides, split)) = self.next_match(&state, goal) else {
            return self.prove(state, goal, 1);
        };
        let mut arms = vec![];
        for side in sides {
            match self.by_forms(self.under(&state, side)?, goal)? {
                Some(plan) => arms.push(plan),
                None => return Ok(None),
            }
        }
        let end = End::Split(arms, split);
        Ok(Some(Plan { state, goal, end }))
    }

    /// The plan of `by_forms`, or a better one that is soon found.
    fn matched(&self, state: &State, goal: F) -> Result<Option<Plan>, Stop> {
        let Some(plan) = self.by_forms(state.clone(), goal)? else {
            return Ok(None);
        };
        let mut best = Best::default();
        best.offer(self, plan);
        for depth in [1, 2] {
            let left = self.work.get();
            self.work.set(left.min(BETTER));
            let other = self.prove(state.clone(), goal, depth);
            let spent = left.min(BETTER) - self.work.get();
            self.work.set(left - spent);
            self.hopeless.borrow_mut().clear();
            if let Ok(Some(other)) = other {
                best.offer(self, other);
                break;
            }
        }
        Ok(best.plan)
    }

    fn prove(&self, mut state: State, goal: F, depth: usize) -> Result<Option<Plan>, Stop> {
        if let Some(end) = self.ended(&mut state, goal)? {
            return Ok(Some(Plan { state, goal, end }));
        }
        if depth == 0 {
            return Ok(None);
        }
        // The same suppositions in another order are the same place.
        let mut opened = state.opened.clone();
        opened.sort_unstable();
        let place = (opened, state.facts.count(), depth);
        if self.hopeless.borrow().contains(&place) {
            return Ok(None);
        }
        let mut enough = None;
        let mut best = Best::default();
        for (sides, split) in self.splits(&state, goal)? {
            if let Some(arms) = self.arms(&state, &sides, goal, depth - 1)? {
                let (state, end) = (state.clone(), End::Split(arms, split.clone()));
                best.offer(self, Plan { state, goal, end });
            }
            if self.style.joined_arms
                && let Some(plan) = self.joined(&state, goal, &sides, split, depth - 1)?
            {
                best.offer(self, plan);
            }
            // The deeper the look, the longer a better one is sought.
            if best.plan.is_some() {
                let least =
                    *enough.get_or_insert(self.work.get().saturating_sub(SETTLE << (2 * depth)));
                if self.work.get() < least {
                    break;
                }
            }
        }
        if let Some(plan) = self.whole_denied(&state, goal)? {
            best.offer(self, plan);
        }
        if self.style.joined_arms
            && let Some(plan) = self.forward(&state, goal)?
        {
            best.offer(self, plan);
        }
        if best.plan.is_none() {
            self.hopeless.borrow_mut().insert(place);
        }
        Ok(best.plan)
    }

    /// `A or C`, for the goal `C or A or B`.
    fn narrower(&self, state: &State, goal: F) -> Option<Key> {
        let forms = self.forms;
        let Node::Or(sides) = forms.node(forms.plain(goal)) else {
            return None;
        };
        let sides: Vec<_> = sides.iter().map(|&f| forms.key(f)).collect();
        let mut ors = self.open_ors(state).into_iter();
        let within = |ors: &[F]| ors.iter().all(|&f| sides.contains(&forms.key(f)));
        ors.find(|(_, ors)| within(ors)).map(|(key, _)| key)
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

    /// `A or not B` from `if not A and B { .. false }`: one case in place of
    /// one inside another.
    fn whole_denied(&self, state: &State, goal: F) -> Result<Option<Plan>, Stop> {
        let case = self.forms.denied(goal);
        if self.forms.parts(case).len() < 2 {
            return Ok(None);
        }
        let Some(fact) = self.refuted(state, case)? else {
            return Ok(None);
        };
        let mut state = state.clone();
        self.add(&mut state, Fact { form: goal, ..fact });
        let end = End::Known(vec![self.forms.key(goal)]);
        Ok(Some(Plan { state, goal, end }))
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
        let mut after = state.clone();
        match self.join(&mut after, goal, sides, split)? {
            true => self.prove(after, goal, depth),
            false => Ok(None),
        }
    }

    // The dilemma rule of Stålmarck's method, after [ThakurReps2012] §2.1,
    // Fig. 5: go on after a split with what all branches share. A dead branch
    // does not count. Adapted: the split may also be a written "or" of any
    // width, and only formulas of the problem are shared.
    /// Add what the arms share. False if that is nothing, or no more than
    /// the goal itself, which each arm can say for itself.
    fn join(&self, after: &mut State, goal: F, sides: &[F], split: Split) -> Result<bool, Stop> {
        let mut arms = vec![];
        for &side in sides {
            let mut arm = self.under(after, side)?;
            self.close(&mut arm, goal)?;
            arms.push(arm);
        }
        let live: Vec<_> = arms.iter().filter(|arm| arm.clash.is_none()).collect();
        if live.len() < 2 {
            return Ok(false);
        }
        let mut shared = vec![];
        for &f in &self.wanted {
            if self.unknown(after, f)
                && live.iter().all(|arm| self.holds(arm, f))
                && self.speaks(after, f)
            {
                let costs = live.iter().map(|arm| arm.cost(&self.truth(arm, f).1));
                shared.push((costs.fold(0.0, f64::max), f));
            }
        }
        // `A` before `A or C`, which costs the same.
        let size = |f| self.forms.atoms(f).len();
        shared.sort_by(|a, b| a.0.total_cmp(&b.0).then(size(a.1).cmp(&size(b.1))));
        let first = shared.first().is_none_or(|&(_, f)| f == goal);
        if first {
            return Ok(false);
        }
        let level = after.level;
        let needs = |f| {
            let mut needs = Needs::default();
            for arm in &arms {
                let keys = match arm.clash {
                    Some(_) => arm.clashing(),
                    None => self.truth(arm, f).1,
                };
                self.needs(arm, &keys, level, &mut needs);
            }
            [split.known.clone(), needs.rules, needs.facts].concat()
        };
        let needs: Vec<_> = shared.iter().map(|&(_, f)| needs(f)).collect();
        let rests = needs.concat();
        let join = Rc::new(Join { arms, split, rests });
        for (&(_, f), needs) in shared.iter().zip(needs) {
            if !self.unknown(after, f) || after.clash.is_some() {
                continue;
            }
            let join = join.clone();
            let how = How::Joined { join, needs };
            self.add(after, Fact::new(f, how, None, vec![], 4.0));
            self.saturate(after)?;
        }
        Ok(true)
    }

    /// Read one known "or" after another, each as one block whose arms stop
    /// at what they share, until the goal is there.
    fn forward(&self, state: &State, goal: F) -> Result<Option<Plan>, Stop> {
        let mut after = state.clone();
        loop {
            let mut moved = false;
            for (sides, split) in self.stated_splits(&after) {
                if sides.iter().any(|&side| !self.unknown(&after, side)) {
                    continue;
                }
                if !self.join(&mut after, goal, &sides, split.clone())? {
                    let Some(arms) = self.arms(&after, &sides, goal, 0)? else {
                        continue;
                    };
                    let (state, end) = (after, End::Split(arms, split));
                    return Ok(Some(Plan { state, goal, end }));
                }
                moved = true;
                self.close(&mut after, goal)?;
                let end = match self.truth(&after, goal) {
                    _ if after.clash.is_some() => End::Clash,
                    (Some(true), keys) => End::Known(keys),
                    _ => continue,
                };
                let state = after;
                return Ok(Some(Plan { state, goal, end }));
            }
            if !moved {
                return Ok(None);
            }
        }
    }

    /// The splits that a known "or" announces.
    fn stated_splits(&self, state: &State) -> Vec<(Vec<F>, Split)> {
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
        found
    }

    // [DavisEtAl1962] splitting rule: prove it with the atom true and with it
    // false. Adapted: a written "or" is split into its own sides first, and
    // only atoms written in the problem are split on.
    fn splits(&self, state: &State, goal: F) -> Result<Vec<(Vec<F>, Split)>, Stop> {
        let mut found = self.stated_splits(state);
        found.extend(self.matches(state));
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
                    || self.forms.test(atom).is_some()
                    || !self.speaks(state, atom)
                    || self.reads_other(state, atom)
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

    // [Korf1985] §4, depth-first iterative deepening: try depth 0, 1, 2, ..
    // and start over each time, so the first plan has the least depth.
    // Local: a block that is followed by another split takes up a depth too,
    // unless `forward` reads it. The goal itself is split on only after all
    // depths have failed.
    /// Prove one leaf at the least depth that works. A split on the goal
    /// itself is a proof by contradiction in disguise, so it comes last.
    pub fn leaf(
        &self,
        root: &State,
        suppose: &[F],
        goal: F,
        deepest: usize,
    ) -> Result<Option<Plan>, Stop> {
        let mut state = root.clone();
        state.level += usize::from(!suppose.is_empty());
        for &f in suppose {
            self.suppose(&mut state, f);
        }
        for banned in [self.forms.key(goal).abs(), 0] {
            self.banned.set(banned);
            self.hopeless.borrow_mut().clear();
            for depth in 0..=deepest {
                if depth == 1
                    && !self.values.is_empty()
                    && let Some(plan) = self.matched(&state, goal)?
                {
                    return Ok(Some(plan));
                }
                if let Some(plan) = self.prove(state.clone(), goal, depth)? {
                    let split = matches!(plan.end, End::Split(..));
                    let more = depth < deepest && !split && Used::by(self, &plan).refuted;
                    return match more {
                        true => self.direct(state, plan, depth + 1).map(Some),
                        false => Ok(Some(plan)),
                    };
                }
            }
        }
        Ok(None)
    }

    /// `if A { .. } else { .. }` may read better than to refute A first. One
    /// side of a known "or" is refuted all the same.
    fn direct(&self, state: State, plan: Plan, depth: usize) -> Result<Plan, Stop> {
        let goal = plan.goal;
        let mut best = Best::default();
        best.offer(self, plan);
        self.direct.set(true);
        self.hopeless.borrow_mut().clear();
        let other = self.prove(state, goal, depth);
        self.direct.set(false);
        let plain = |end: &End| !matches!(end, End::Split(_, split) if split.shape == Shape::Cases);
        if let Some(other) = other?.filter(|other| plain(&other.end)) {
            best.offer(self, other);
        }
        Ok(best.plan.expect("one was offered"))
    }
}
