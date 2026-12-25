//! R-STEPS-28. The bridge to the judge in `core`. It hands over committed
//! rows and turns the rows of an answer into evidence with actual binders.
use super::*;
use crate::core::{Answer, Core, Exhausted, Line, Reason, RowId};

/// Work that one written line may spend.
pub(super) const LINE: usize = 262_144;

/// Its scope, its formula, and the rows that meet it.
pub(crate) type MetGoal<'p, 'a> = (usize, &'p Formula<'a>, Vec<usize>);

impl<'a> Proof<'a> {
    // Only committed rows. A failed line never reaches the judge.
    fn inform(&self, core: &mut Core<'a>, judged: usize, end: usize) {
        for scope in &self.scopes[core.places()..] {
            if scope.assumption.is_some_and(|a| a >= end) {
                break;
            }
            let guards = scope.guards();
            let guards: Vec<_> = guards
                .iter()
                .map(|&a| (&self.facts[a].formula, a))
                .collect();
            core.place(scope.parent, &guards);
        }
        for (id, fact) in self.facts[..end].iter().enumerate().skip(judged) {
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
    pub(crate) fn core_at(&self, end: usize) -> Core<'a> {
        let mut core = Core::default();
        self.inform(&mut core, 0, end);
        core
    }

    pub(super) fn with_core<T>(&mut self, ask: impl FnOnce(&Self, &mut Core<'a>) -> T) -> T {
        let mut core = std::mem::take(&mut self.core);
        self.inform(&mut core, self.judged, self.facts.len());
        self.judged = self.facts.len();
        let result = ask(self, &mut core);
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
            core.judge(leaves, line, work)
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
        let parts = |a: usize| self.facts[a].key.conjuncts();
        let mut wanted: BTreeSet<_> = inner.iter().flat_map(|&a| parts(a)).collect();
        let mut path = self.suppositions(scope);
        path.retain(|&a| {
            let before = wanted.len();
            parts(a).iter().for_each(|part| _ = wanted.remove(part));
            wanted.len() < before
        });
        path
    }

    /// What meets a goal. `close` needs no citation: a goal that is not
    /// already stated or shown is denied and forced over the rows.
    pub(crate) fn goal_support(
        &self,
        core: &mut Core<'a>,
        (scope, formula): (usize, &Formula<'a>),
        end: usize,
        work: &mut usize,
    ) -> Result<Option<Vec<Witness>>> {
        if let Some(found) = self.visible_support(scope, formula, end, work)? {
            return Ok(Some(found));
        }
        let line = Line {
            claim: formula,
            reason: Reason::Local(formula),
            floor: 0,
            usable: &|row, at| self.usable(row, at),
        };
        let mut own = LINE.min(*work);
        let before = own;
        let found = core.holds(scope, line, false, &mut own);
        *work -= before - own;
        let found = found.map_err(|_| self.exhausted())?;
        Ok(found.map(|(_, rows)| self.witnesses_before(scope, &rows, end)))
    }

    /// Every goal that `close` met, with the rows that meet it.
    pub(crate) fn met_goals(&self) -> std::result::Result<Vec<MetGoal<'_, 'a>>, String> {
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
