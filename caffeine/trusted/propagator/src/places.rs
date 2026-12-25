//! R-STEPS-35. [Gentzen1935I] §II.2.21, [Pfenning2023NaturalDeduction]
//! §§3–5. A result at a place is one clause: its suppositions give it.
//! Inside the place the clause acts as the result. Outside it acts as the
//! implication it shows. Closing a brace therefore publishes nothing.
use super::letters::{FALSE, Lit, Owner, Shape, TRUE};
use super::state::{Known, Level, NEVER, Slot, State, Why, spend};
use super::{Core, Exhausted, RowId, Usable};
use caffeine_language::key::Key;
use caffeine_language::syntax::Formula;
use std::collections::BTreeSet;

pub(super) struct Place {
    pub(super) parent: Option<usize>,
    // The block it is a case of.
    pub(super) block: Option<usize>,
    // Each part of a supposition, with the row that states it.
    pub(super) own: Vec<(Lit, RowId)>,
    // Parts that the others make redundant.
    pub(super) loose: Vec<(Lit, RowId)>,
    // The part of every supposition on the path.
    all: BTreeSet<Lit>,
    pub(super) whole: Lit,
}

pub(super) struct Posted {
    pub part: Lit,
    pub known: Known,
}

/// A row under suppositions, filed by a member of its denied result.
#[derive(Clone)]
pub(super) struct Export {
    place: usize,
    denied: BTreeSet<Lit>,
    row: RowId,
}

impl<'a> Core<'a> {
    /// Open the next place. The caller numbers places consecutively.
    pub fn place(
        &mut self,
        (parent, block): (Option<usize>, Option<usize>),
        suppositions: &[(&Formula<'a>, RowId)],
    ) {
        let mut own = vec![];
        let mut loose = vec![];
        for (formula, row) in suppositions {
            let lit = self.db.formula(formula);
            self.keep_truths(self.places.len(), formula, *row);
            let absorbed = self.absorbed(formula, lit).into_iter();
            loose.extend(absorbed.map(|part| (part, *row)));
            own.extend(self.db.parts(lit).into_iter().map(|part| (part, *row)));
        }
        let mut all = parent.map_or_else(BTreeSet::new, |p| self.places[p].all.clone());
        all.extend(own.iter().map(|part| part.0));
        let whole = self.db.and(own.iter().map(|part| part.0).collect());
        self.places.push(Place {
            parent,
            block,
            own,
            loose,
            all,
            whole,
        });
        for (formula, row) in suppositions {
            self.keep_sides(self.places.len() - 1, formula, *row);
        }
        self.db.tested_at(self.places.len() - 1);
    }

    pub fn places(&self) -> usize {
        self.places.len()
    }

    /// From the root to this place.
    pub(super) fn path(&self, mut place: usize) -> Vec<usize> {
        let mut path = vec![place];
        while let Some(parent) = self.places[place].parent {
            path.push(parent);
            place = parent;
        }
        path.reverse();
        path
    }

    // `(A implies B) and B` is just B, but the author wrote both parts and
    // may use either.
    pub(super) fn absorbed(&mut self, formula: &Formula<'a>, whole: Lit) -> Vec<Lit> {
        let written = formula.parts();
        if written.len() < 2 {
            return vec![];
        }
        let kept: BTreeSet<_> = self.db.parts(whole).into_iter().collect();
        let written = written.into_iter().map(|part| self.db.formula(part));
        let written: BTreeSet<_> = written.collect();
        let split: Vec<_> = written.iter().flat_map(|&lit| self.db.parts(lit)).collect();
        let lost = split
            .into_iter()
            .filter(|l| *l != TRUE && !kept.contains(l));
        lost.collect()
    }

    // `(A and B) or A` is just A. The author may still rule out the first
    // side, or use `F implies C` where F itself mentions C.
    fn keep_sides(&mut self, place: usize, formula: &Formula<'a>, row: RowId) {
        for part in formula.parts() {
            let mut sides = BTreeSet::new();
            self.written_sides(part, true, &mut sides);
            let whole = self.db.formula(part);
            let simple = self.db.sides(whole) == sides;
            if !simple && !sides.iter().any(|&l| l == TRUE || sides.contains(&!l)) {
                self.clause(place, sides, row);
            }
        }
    }

    fn written_sides(&mut self, formula: &Formula<'a>, positive: bool, out: &mut BTreeSet<Lit>) {
        match (formula, positive) {
            (Formula::Not(inner), _) => self.written_sides(inner, !positive, out),
            (Formula::Or(parts), true) | (Formula::And(parts), false) => {
                for part in parts {
                    self.written_sides(part, positive, out);
                }
            }
            (Formula::Implies(head, tail), true) => {
                self.written_sides(head, false, out);
                self.written_sides(tail, true, out);
            }
            _ => _ = out.insert(self.db.formula(formula).signed(!positive)),
        }
    }

    // The parts of a row that are true by form.
    fn keep_truths(&mut self, place: usize, formula: &Formula<'a>, row: RowId) {
        for part in formula.parts() {
            if self.db.formula(part) == TRUE {
                self.truths.push((place, Key::of(part), row));
            }
        }
    }

    pub fn post(&mut self, place: usize, formula: &Formula<'a>, row: RowId) {
        let lit = self.db.formula(formula);
        let parts = self.db.parts(lit);
        self.keep_truths(place, formula, row);
        self.keep_sides(place, formula, row);
        if parts.len() > 1 {
            // `(A or B) implies (C and D)` has no single division.
            self.export(place, lit, row);
        }
        for part in parts.into_iter().chain(self.absorbed(formula, lit)) {
            if part != TRUE {
                self.file(place, part, row, false);
                self.export(place, part, row);
            }
        }
        self.match_new();
        self.db.tested_at(place);
    }

    fn clause(&mut self, place: usize, sides: impl IntoIterator<Item = Lit>, row: RowId) {
        let path = self.path(place);
        let whole = path.iter().map(|&p| self.places[p].whole);
        let mut lits: Vec<_> = whole.filter(|&h| h != TRUE).map(|h| !h).collect();
        let guards = lits.len();
        lits.extend(sides);
        self.db.clause(lits, Owner::Row { row, place, guards });
    }

    fn file(&mut self, place: usize, part: Lit, row: RowId, shown: bool) {
        self.clause(place, [part], row);
        let known = Known {
            level: NEVER,
            shown,
            foreign: true,
            row,
            place,
        };
        self.posted.push(Posted { part, known });
    }

    // A written implication that says what a deeper row shows is itself a
    // row further out. A deeper `false` refutes what separates the places.
    fn export(&mut self, place: usize, part: Lit, row: RowId) {
        let path = self.path(place);
        if self.places[place].all.is_empty() {
            return;
        }
        if part == FALSE {
            for &outer in &path[..path.len() - 1] {
                let rest = self.places[place].all.difference(&self.places[outer].all);
                let rest: Vec<_> = rest.map(|&l| !l).collect();
                if !rest.is_empty() {
                    let refuted = self.db.or(rest);
                    self.file(outer, refuted, row, true);
                }
            }
            return;
        }
        let denied: BTreeSet<_> = match self.db.shape(part) {
            Shape::And(_) if !part.negative() => BTreeSet::from([!part]),
            _ => self.db.parts(!part).into_iter().collect(),
        };
        let key = *denied.first().expect("a denied part");
        let export = Export { place, denied, row };
        for group in self.db.containing.get(&key).cloned().unwrap_or_default() {
            if self.db.written[..self.matched]
                .binary_search(&group)
                .is_ok()
            {
                self.meet(group, &export);
            }
        }
        self.exports.entry(key).or_default().push(export);
    }

    pub(super) fn match_new(&mut self) {
        while let Some(&group) = self.db.written.get(self.matched) {
            self.matched += 1;
            for member in self.db.parts(group) {
                for export in self.exports.get(&member).cloned().unwrap_or_default() {
                    self.meet(group, &export);
                }
            }
        }
    }

    // `not group` says that the other members imply the row's result.
    fn meet(&mut self, group: Lit, export: &Export) {
        let Shape::And(members) = self.db.shape(group) else {
            return;
        };
        let size = members.len();
        let inner = &self.places[export.place].all;
        let fits = size <= inner.len() + export.denied.len();
        let members: BTreeSet<_> = members.iter().copied().collect();
        self.db.work += 1 + size;
        if !fits
            || !export.denied.is_subset(&members)
            || !members
                .difference(&export.denied)
                .all(|l| inner.contains(l))
        {
            return;
        }
        let outer = self.path(export.place).into_iter().find(|&outer| {
            let inner = &self.places[export.place].all;
            inner
                .difference(&self.places[outer].all)
                .all(|l| members.contains(l))
        });
        if let Some(outer) = outer {
            self.file(outer, !group, export.row, true);
        }
    }
}

impl Core<'_> {
    /// The same question at another place.
    pub(super) fn below(
        &mut self,
        state: &State,
        place: usize,
        work: &mut usize,
    ) -> Result<State, Exhausted> {
        let path = self.path(place);
        spend(work, state.forced.len())?;
        self.enter(state.clone(), &path, work)
    }

    pub(super) fn enter(
        &mut self,
        mut state: State,
        path: &[usize],
        work: &mut usize,
    ) -> Result<State, Exhausted> {
        let shared = state.path.iter().zip(path);
        let mut shared = shared.take_while(|(a, b)| a == b).count();
        let moved = shared < state.path.len() || shared < path.len();
        if shared < state.path.len() {
            // The place is in a finished block, so not always further in.
            spend(work, state.forced.len())?;
            state.leave(&self.db, shared);
            shared = state.path.len();
        }
        if state.path.is_empty() {
            state.take_tests(&self.db, path);
        }
        state.catch_up(&mut self.db, work)?;
        for (level, &place) in path.iter().enumerate().skip(shared) {
            state.path.push(place);
            let here = &self.places[place];
            for &(part, row) in here.own.iter().chain(&here.loose) {
                state.put(part, level, Why::Row(row), Slot::Given);
                let known = Known {
                    level,
                    shown: false,
                    foreign: false,
                    row,
                    place,
                };
                state.rows.entry(part).or_insert(known);
            }
        }
        state.run(&mut self.db, None, work)?;
        for place in state.levels.len()..self.places.len() {
            state.levels.push(self.level(&state, place));
        }
        if moved {
            spend(work, self.places.len())?;
            state.levels = (0..self.places.len())
                .map(|place| self.level(&state, place))
                .collect();
            state.seen_rows = 0;
        }
        self.list(&mut state, work)?;
        Ok(state)
    }

    // The rows filed since this state was made.
    fn list(&self, state: &mut State, work: &mut usize) -> Result<(), Exhausted> {
        for posted in &self.posted[state.seen_rows..] {
            let level = state.levels[posted.known.place];
            if level < NEVER {
                let known = Known {
                    level,
                    foreign: state.path[level] != posted.known.place,
                    ..posted.known
                };
                let old = state.rows.entry(posted.part).or_insert(known);
                *old = known.min(*old);
            }
        }
        spend(work, self.posted.len() - state.seen_rows)?;
        state.seen_rows = self.posted.len();
        Ok(())
    }

    /// R-STEPS-35. What a finished block shows is an implication further out,
    /// as good as a line that says it. Write those that can settle one of
    /// these parts, for writing all of them would cost more than the proof.
    pub(super) fn recall(
        &mut self,
        state: &mut State,
        parts: &[Lit],
        work: &mut usize,
    ) -> Result<(), Exhausted> {
        let sides: Vec<_> = parts.iter().map(|&part| self.db.sides(part)).collect();
        let atoms = |lit: &Lit| self.db.atoms(*lit);
        let wanted: Vec<_> = sides.iter().flatten().map(atoms).collect();
        let mut groups = vec![];
        for export in self.exports.values().flatten() {
            spend(work, 1)?;
            if state.path.contains(&export.place) {
                continue;
            }
            let path = self.path(export.place);
            let shared = path.iter().rfind(|place| state.path.contains(place));
            let outer = *shared.expect("the root is on every path");
            let all = &self.places[outer].all;
            let mut group: BTreeSet<_> = self.places[export.place].all.difference(all).collect();
            group.extend(&export.denied);
            spend(work, group.len())?;
            let within: BTreeSet<_> = group.iter().flat_map(|lit| atoms(lit)).collect();
            if wanted.iter().any(|side| side.is_subset(&within))
                || sides
                    .iter()
                    .any(|sides| group.iter().all(|&&lit| sides.contains(&!lit)))
            {
                let group = group.into_iter().copied().collect();
                groups.push((outer, group, export.row));
            }
        }
        for (outer, group, row) in groups {
            // It may come to less, as `not A implies A` is A.
            let shown = !self.db.and(group);
            for part in self.db.parts(shown) {
                if part != TRUE {
                    self.file(outer, part, row, true);
                }
            }
        }
        self.match_new();
        self.list(state, work)
    }

    /// R-STEPS-33. `A implies B` is asked by supposing A. A row that needs
    /// only A besides what holds here is then as good as one stated here.
    /// So a line of a finished block can be cited for what the block shows.
    pub(super) fn reach(
        &self,
        state: &mut State,
        claim: Lit,
        work: &mut usize,
    ) -> Result<Vec<(Lit, Option<Known>)>, Exhausted> {
        let supposed: BTreeSet<_> = self.db.sides(claim).iter().map(|&l| !l).collect();
        let level = |place: &Place| {
            let mut rest = place.all.clone();
            rest.retain(|lit| !supposed.contains(lit));
            let helps = rest.len() < place.all.len();
            let path = || state.path.iter();
            let level = helps.then(|| path().position(|&p| rest.is_subset(&self.places[p].all)));
            level.flatten().unwrap_or(NEVER)
        };
        spend(work, self.places.len())?;
        let levels: Vec<_> = self.places.iter().map(level).collect();
        let mut hidden = vec![];
        if levels.iter().all(|&level| level == NEVER) {
            return Ok(hidden);
        }
        spend(work, self.posted.len())?;
        for posted in &self.posted {
            let level = levels[posted.known.place];
            let old = state.rows.get(&posted.part).copied();
            if level < old.map_or(NEVER, |known| known.level) {
                let known = Known {
                    level,
                    foreign: true,
                    ..posted.known
                };
                hidden.push((posted.part, old));
                state.rows.insert(posted.part, known);
            }
        }
        Ok(hidden)
    }

    /// Use a stated row as evidence. One from a sibling place also needs
    /// the rows that supply its suppositions here.
    pub(super) fn admit(
        &self,
        state: &State,
        known: Known,
        usable: Usable,
        out: &mut BTreeSet<RowId>,
    ) {
        out.insert(known.row);
        if !known.foreign || usable(known.row, state.path[known.level]) {
            return;
        }
        let wanted = &self.places[known.place].all;
        for &place in &state.path[..=known.level] {
            let own = self.places[place].own.iter();
            out.extend(own.filter(|(l, _)| wanted.contains(l)).map(|(_, row)| row));
        }
    }

    // The outermost place on the path that has all suppositions of another.
    fn level(&self, state: &State, place: usize) -> Level {
        let wanted = &self.places[place].all;
        state
            .path
            .iter()
            .position(|&p| p == place || wanted.is_subset(&self.places[p].all))
            .unwrap_or(NEVER)
    }
}
