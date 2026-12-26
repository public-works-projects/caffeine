//! R-STEPS-28. The bridge to the judge in `core`. It hands over committed
//! rows and turns the rows of an answer into evidence with actual binders.
use super::*;
use caffeine_language::key::Key;
use caffeine_propagator::{Answer, Core, Exhausted, Line, Reason, RowId};

/// Work that the questions of one written line may take. It points at a step
/// that is too large by itself, long before the proof has used up its work.
pub(super) const LINE: usize = 262_144;

pub(super) const TOO_MUCH: &str =
    "This proof is too much work to check. Divide it into smaller proofs.";

/// Its scope, its formula, and the rows that meet it.
pub type MetGoal<'p, 'a> = (usize, &'p Formula<'a>, Vec<usize>);

impl<'a> Proof<'a> {
    // Only committed rows. A failed line never reaches the judge.
    fn inform(&self, core: &mut Core<'a>, judged: usize, end: usize) {
        // Everything arrives in the order of the text, however much of it
        // comes at once. So a judge made anew is the same judge.
        let mut next = judged;
        for scope in &self.scopes[core.places()..] {
            let first = scope.assumption.unwrap_or(next);
            if scope.parent.is_some() && first >= end {
                break;
            }
            self.post(core, next, first);
            next = next.max(first);
            let guards = scope.guards();
            let guards: Vec<_> = guards
                .iter()
                .map(|&a| (&self.facts[a].formula, a))
                .collect();
            let block = scope.arm.as_ref().map(|arm| arm.block);
            core.place((scope.parent, block), &guards);
        }
        self.post(core, next, end);
    }

    fn post(&self, core: &mut Core<'a>, first: usize, end: usize) {
        for (id, fact) in self.facts[..end].iter().enumerate().skip(first) {
            // Places hold the suppositions. A part has its whole row, and
            // a conditional has the row inside its place.
            if !matches!(
                fact.origin,
                Origin::Assume | Origin::Part { .. } | Origin::Conditional { .. }
            ) {
                core.post(fact.scope, &fact.formula, id);
            }
        }
    }

    /// The judge as it stood after an earlier row, for display.
    pub fn core_at(&self, end: usize) -> Core<'a> {
        let mut core = Core::new(&self.forms);
        self.inform(&mut core, 0, end);
        core
    }

    /// The same for a reply, which must not take as long as the check.
    pub fn core_shown(&self, end: usize) -> Core<'a> {
        let mut core = self.core_at(end);
        core.allowance.0 /= 16;
        core
    }

    pub(super) fn with_core<T>(&mut self, ask: impl FnOnce(&Self, &mut Core<'a>) -> T) -> T {
        let mut core = std::mem::take(&mut self.core);
        #[cfg(any(test, feature = "deaf"))]
        if caffeine_propagator::deaf::ANEW.get() {
            (core, self.judged) = (Core::new(&self.forms), 0);
        }
        self.inform(&mut core, self.judged, self.facts.len());
        self.judged = self.facts.len();
        core.allowance.0 = self.work;
        let result = ask(self, &mut core);
        self.work = core.allowance.0;
        self.core = core;
        result
    }

    pub(super) fn usable(&self, row: RowId, scope: usize) -> bool {
        self.visible(&self.facts[row], scope, &mut usize::MAX.clone())
            .unwrap_or(false)
    }

    // The open ends of the current brace.
    pub(super) fn leaves(&self) -> Vec<usize> {
        let mut inner = vec![false; self.scopes.len()];
        for scope in &self.scopes[1..] {
            if scope.frame == self.active
                && scope.arm.is_none()
                && let Some(parent) = scope.parent
            {
                inner[parent] = true;
            }
        }
        (0..self.scopes.len())
            .filter(|&s| self.scopes[s].frame == self.active && !inner[s])
            .collect()
    }

    pub(super) fn judge(
        &mut self,
        leaves: &[usize],
        claim: &Formula<'a>,
        reason: Reason<'_, 'a>,
        brief: bool,
        work: &mut usize,
    ) -> std::result::Result<Vec<Answer>, Exhausted> {
        let floor = self.active;
        self.with_core(|proof, core| {
            let line = Line {
                claim,
                reason,
                floor,
                usable: &|row, scope| proof.usable(row, scope),
            };
            core.judge(leaves, line, brief, work)
        })
    }

    /// Use each row at this scope. A row from elsewhere serves as the
    /// implication it shows, through its private conditional if it has one.
    pub(super) fn witnesses(&self, scope: usize, rows: &[RowId]) -> Vec<Witness> {
        self.witnesses_before(scope, rows, self.facts.len())
    }

    fn witnesses_before(&self, scope: usize, rows: &[RowId], end: usize) -> Vec<Witness> {
        let mut found = vec![];
        for &row in rows {
            if self.usable(row, scope) {
                found.push(Witness {
                    id: row,
                    under: vec![],
                });
            } else {
                self.conditional_witness(scope, row, end, &mut found);
            }
        }
        let mut seen = BTreeSet::new();
        found.retain(|w| seen.insert(w.id));
        found.sort_by_key(|w| {
            let fact = &self.facts[w.id];
            let away = !self.ancestor(fact.scope, scope);
            (
                fact.conditional() || !w.under.is_empty(),
                away,
                fact.scope,
                w.id,
            )
        });
        found
    }

    // The outermost conditional, with those of its suppositions that hold.
    fn conditional_witness(&self, scope: usize, row: RowId, end: usize, found: &mut Vec<Witness>) {
        let (mut chain, mut best) = (row, None);
        let (mut above, mut used) = (vec![], vec![]);
        for (id, fact) in self.facts[..end].iter().enumerate().skip(row + 1) {
            if let Origin::Conditional { body, guards } = &fact.origin
                && *body == chain
            {
                chain = id;
                above.extend(guards.iter().copied());
                if self.usable(id, scope) {
                    best = Some(id);
                    used.clone_from(&above);
                }
            }
        }
        if let Some(id) = best {
            found.extend(rows(&[id]));
            let (here, away): (Vec<_>, Vec<_>) =
                used.into_iter().partition(|&a| self.usable(a, scope));
            found.extend(rows(&here));
            found.extend(rows(&self.repeated(scope, &away)));
            return;
        }
        let support = self.facts[row].support.iter().copied();
        let under: Vec<_> = support.filter(|&a| !self.usable(a, scope)).collect();
        found.extend(rows(&self.repeated(scope, &under)));
        found.push(Witness { id: row, under });
    }

    // A block can suppose again what holds outside it. Its rows then name
    // the inner supposition, but further out the outer one is what counts.
    fn repeated(&self, scope: usize, inner: &[usize]) -> Vec<usize> {
        let parts = |a: usize| self.facts[a].same.conjuncts();
        let mut wanted: BTreeSet<_> = inner.iter().flat_map(|&a| parts(a)).collect();
        let mut path = self.suppositions(scope);
        path.retain(|&a| {
            let before = wanted.len();
            parts(a).iter().for_each(|part| _ = wanted.remove(part));
            wanted.len() < before
        });
        path
    }

    /// What meets a goal. `close` needs no citation: a goal is denied and
    /// forced over the rows.
    pub fn goal_support(
        &self,
        core: &mut Core<'a>,
        goal: (usize, &Formula<'a>),
        end: usize,
        work: &mut usize,
    ) -> Result<Option<Vec<Witness>>> {
        let met = self.met(core, goal, end, work)?;
        Ok(met.map(|(rows, _)| rows))
    }

    pub(super) fn met(
        &self,
        core: &mut Core<'a>,
        (scope, formula): (usize, &Formula<'a>),
        end: usize,
        work: &mut usize,
    ) -> Result<Option<(Vec<Witness>, Approval)>> {
        let line = Line {
            claim: formula,
            reason: Reason::Local(formula),
            floor: 0,
            usable: &|row, at| self.usable(row, at),
        };
        // A goal is about the whole proof, so it is not held to one step.
        let found = core.holds(scope, line, false, work);
        let found = found.map_err(|_| self.exhausted())?;
        Ok(found.map(|held| {
            let rows: Vec<_> = held
                .rows
                .iter()
                .map(|&row| self.precise(row, formula))
                .collect();
            (self.witnesses_before(scope, &rows, end), held.approval)
        }))
    }

    /// Let the judge confirm a row that the text does not state itself.
    pub(super) fn confirm(
        &mut self,
        premises: &[usize],
        claim: &Formula<'a>,
        span: &Span,
    ) -> Result<Option<Approval>> {
        let mut work = LINE;
        let premises: Vec<_> = premises.iter().map(|&id| &self.facts[id].formula).collect();
        let approval = Core::confirm(&self.forms, &premises, claim, &mut work).unwrap_or(None);
        self.charge(LINE - work, span)?;
        Ok(approval)
    }

    // Name the part of a row that is the goal or one side of it.
    fn precise(&self, row: RowId, goal: &Formula<'a>) -> RowId {
        let goal = Key::of(goal);
        let sides = match &goal {
            Key::Or(sides) => sides.as_slice(),
            _ => &[],
        };
        if !matches!(self.facts[row].formula, Formula::And(_)) {
            return row;
        }
        let part = |wanted: &dyn Fn(&Key<'a>) -> bool| {
            let mut parts = self.facts.iter().enumerate().skip(row + 1);
            parts.find(|(_, fact)| {
                matches!(fact.origin, Origin::Part { source, .. } if source == row)
                    && wanted(&fact.key)
            })
        };
        let part = part(&|key| *key == goal).or_else(|| part(&|key| sides.contains(key)));
        part.map_or(row, |found| found.0)
    }

    /// Say so if the proof as a whole is too much, else what was too much.
    pub fn limit(core: &Core, other: &'static str) -> &'static str {
        match core.allowance.0 {
            0 => TOO_MUCH,
            _ => other,
        }
    }

    pub(super) fn exhausted(&self) -> caffeine_language::Diagnostic {
        caffeine_language::Diagnostic {
            span: self.span.clone(),
            status: "unsupported",
            message: TOO_MUCH.into(),
        }
    }

    /// Every goal that `close` met, with the rows that meet it.
    pub fn met_goals(&self) -> std::result::Result<Vec<MetGoal<'_, 'a>>, String> {
        let end = self.facts.len();
        let mut core = self.core_at(end);
        let mut met = vec![];
        for goal in self.goals.iter().filter(|g| g.opened.is_none()) {
            let wanted = (goal.scope, &goal.formula);
            let found = self.goal_support(&mut core, wanted, end, &mut usize::MAX.clone());
            let found = found.map_err(|error| error.message)?;
            let rows = found.ok_or_else(|| format!("Still need {}", goal.formula))?;
            met.push((goal.scope, &goal.formula, ids(&rows)));
        }
        Ok(met)
    }
}
