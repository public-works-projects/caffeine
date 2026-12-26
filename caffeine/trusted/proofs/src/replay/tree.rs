//! R-STEPS-10/16. Implication introduction is replayed per original goal.
//! Only actual openings supply labels for reuse across paths.
use super::iff::direction;
use super::*;
use caffeine_propagator::Core;

impl<'a> Proof<'a> {
    pub(super) fn add_goals(&mut self, scope: usize, formula: &Formula<'a>) {
        for part in formula.parts() {
            if let Formula::Iff(left, right) = part {
                for reverse in [false, true] {
                    self.goal(scope, direction(left, right, reverse));
                }
            } else {
                self.goal(scope, part.clone());
            }
        }
    }

    fn goal(&mut self, scope: usize, formula: Formula<'a>) {
        self.goals.push(Goal {
            scope,
            formula,
            opened: None,
        });
    }

    // A checked occurrence licenses an opening at its own location.
    // Inheritance alone cannot recursively manufacture new children.
    fn fact_licences(
        &mut self,
        head: &Formula,
        groups: &mut BTreeMap<usize, Vec<usize>>,
        span: &Span,
    ) -> Result<()> {
        let mut extra = 0usize;
        for f in &self.facts {
            if self.scopes[f.scope].frame != self.active {
                continue;
            }
            extra = extra.saturating_add(f.iff_views.iter().map(|f| f.to_string().len()).sum());
            if (!f.identity && matches!(&f.formula, Formula::Implies(h, _) if **h == *head))
                || f.iff_views.iter().any(|v| iff::licences(v, head))
            {
                groups.entry(f.scope).or_default();
            }
        }
        self.licences_again(head, groups);
        for edge in &self.scopes {
            if edge.arm.is_none()
                && edge.again.is_none()
                && let (Some(parent), Some(a)) = (edge.parent, edge.assumption)
                && self.facts[a].formula == *head
            {
                groups.remove(&parent);
            }
        }
        self.charge(extra, span)
    }

    // A differently written identity can explain a failed opening.
    // It never creates an edge or overrides another eligible source.
    fn blocked_identity(&self, head: &Formula) -> Option<&Formula<'a>> {
        let identity = Formula::Implies(Box::new(head.clone()), Box::new(head.clone()));
        self.facts
            .iter()
            .filter(|f| f.identity)
            .map(|f| &f.formula)
            .find(|f| matches!(f, Formula::Implies(h, _) if **h == *head) || f.same_key(&identity))
    }

    pub(super) fn open(&mut self, head: Formula<'a>, span: &Span) -> Result<()> {
        let mut groups = BTreeMap::<usize, Vec<usize>>::new();
        let mut expected = None;
        self.charge(
            (self.goals.len() + self.facts.len() + self.scopes.len())
                .saturating_mul(1 + head.to_string().len()),
            span,
        )?;
        self.fact_licences(&head, &mut groups, span)?;
        for (id, g) in self.goals.iter().enumerate() {
            if self.scopes[g.scope].frame == self.active
                && g.opened.is_none()
                && let Formula::Implies(h, _) = &g.formula
            {
                expected.get_or_insert(h);
                if **h == head {
                    groups.entry(g.scope).or_default().push(id)
                }
            }
        }
        if groups.is_empty() {
            if let Some(formula) = self.blocked_identity(&head) {
                return fail(
                    "invalid",
                    span.clone(),
                    format!("`{formula}` cannot be opened. It gives no reason to assume `{head}`"),
                );
            }
            return match expected {
                Some(h) => fail(
                    "invalid",
                    span.clone(),
                    format!("Expected `assume {h}`, found `assume {head}`"),
                ),
                None => fail(
                    "invalid",
                    span.clone(),
                    "There is no implication to open here",
                ),
            };
        }
        let label = self.label_for(&head);
        for (parent, goals) in groups {
            self.charge(1 + self.scopes[parent].context.len(), span)?;
            let mut context = self.scopes[parent].context.clone();
            context.insert(label, self.facts.len());
            let child = self.scopes.len();
            self.scopes.push(Scope {
                frame: self.active,
                arm: None,
                label,
                context,
                parent: Some(parent),
                assumption: Some(self.facts.len()),
                again: None,
                span: span.clone(),
            });
            self.record(child, head.clone(), Origin::Assume, span)?;
            for id in goals {
                self.open_goal(id, child, span)?;
            }
        }
        Ok(())
    }

    fn open_goal(&mut self, id: usize, child: usize, span: &Span) -> Result<()> {
        let Formula::Implies(_, tail) = &self.goals[id].formula else {
            unreachable!()
        };
        // At most two retained copies of any currently exposed part.
        if tail
            .parts()
            .iter()
            .any(|part| matches!(part, Formula::Iff(..)))
        {
            let cost = 2 * (1 + tail.to_string().len());
            self.charge(cost, span)?;
        }
        self.goals[id].opened = Some(child);
        let Formula::Implies(_, tail) = &self.goals[id].formula else {
            unreachable!()
        };
        self.add_goals(child, &tail.clone());
        Ok(())
    }

    pub(super) fn finish(&mut self, statement: &Formula<'a>, span: &Span) -> Result<()> {
        let size = self
            .goals
            .iter()
            .filter(|g| g.opened.is_none())
            .map(|g| g.formula.to_string().len())
            .sum::<usize>();
        self.charge(size.saturating_mul(self.facts.len() + 1), span)?;
        let mut work = self.work;
        let before = work;
        self.with_core(|proof, core| proof.meet_goals(core, statement, span, &mut work))?;
        self.charge(before - work, span)?;
        self.close = Some(span.clone());
        Ok(())
    }

    fn meet_goals(
        &self,
        core: &mut Core<'a>,
        statement: &Formula<'a>,
        span: &Span,
        work: &mut usize,
    ) -> Result<()> {
        for goal in self.goals.iter().filter(|g| g.opened.is_none()) {
            #[cfg(test)]
            caffeine_propagator::deaf::step("goal");
            let wanted = (goal.scope, &goal.formula);
            let found = self.goal_support(core, wanted, self.facts.len(), work);
            let Some(ids) = found.map_err(|mut e| {
                e.span = span.clone();
                e
            })?
            else {
                let lacking = self.lacking(core, goal, work);
                return fail("open", span.clone(), self.unmet(goal) + &lacking);
            };
            if self.bindings(goal.scope, &ids, work).is_none() {
                return fail(
                    "unsupported",
                    span.clone(),
                    "Could not bind goal inputs within the work limit",
                );
            }
        }
        // `assume` took the statement apart. Ask for it whole as well.
        #[cfg(test)]
        caffeine_propagator::deaf::step("goal");
        let whole = self.goal_support(core, (0, statement), self.facts.len(), work);
        match whole.map_err(|mut e| {
            e.span = span.clone();
            e
        })? {
            Some(_) => Ok(()),
            None => fail(
                "open",
                span.clone(),
                format!(
                    "Still need {statement} before `done`{}",
                    self.forms.hint(statement)
                ),
            ),
        }
    }

    // The branches of the last block that do not show a goal, if others do.
    // Only in files with data types.
    fn lacking(&self, core: &mut Core<'a>, goal: &Goal<'a>, work: &mut usize) -> String {
        let arms = self.scopes.iter().enumerate().filter_map(|(at, scope)| {
            let arm = scope.arm.as_ref()?;
            (scope.parent == Some(goal.scope)).then_some((at, arm))
        });
        let last = arms.clone().map(|(_, arm)| arm.block).max();
        let arms: Vec<_> = arms.filter(|(_, arm)| Some(arm.block) == last).collect();
        if self.forms.is_empty() {
            return String::new();
        }
        let shows = |&&(at, _): &&(usize, &Arm)| {
            let end = self.facts.len();
            matches!(self.met(core, (at, &goal.formula), end, work), Ok(Some(_)))
        };
        let (shown, open): (Vec<_>, Vec<_>) = arms.iter().partition(shows);
        let headings = open.iter().map(|(_, arm)| format!("`{}`", arm.heading));
        let headings: Vec<_> = headings.collect();
        match headings.as_slice() {
            _ if shown.is_empty() => String::new(),
            [] => String::new(),
            [one] => format!(". The branch {one} does not show it"),
            _ => format!(". The branches {} do not show it", headings.join(", ")),
        }
    }

    fn unmet(&self, goal: &Goal) -> String {
        let mut msg = format!("Still need {} before `done`", goal.formula);
        let mut scope = goal.scope;
        while self.scopes.len() > 2
            && let Some(a) = self.scopes[scope].assumption
        {
            msg += &format!(" under {}", self.facts[a].formula);
            scope = self.scopes[scope].parent.unwrap();
        }
        if let Formula::Implies(h, _) = &goal.formula {
            msg += &format!("; try `assume {h}`")
        }
        msg += self.forms.hint(&goal.formula);
        msg
    }

    pub(super) fn ancestor(&self, ancestor: usize, mut scope: usize) -> bool {
        while scope > ancestor {
            scope = self.scopes[scope].parent.unwrap()
        }
        ancestor == scope
    }

    pub(super) fn record(
        &mut self,
        scope: usize,
        formula: Formula<'a>,
        origin: Origin<'a>,
        span: &Span,
    ) -> Result<()> {
        let key = caffeine_language::key::Key::of(&formula);
        let directions = key.directions();
        if matches!(formula, Formula::Iff(..)) {
            self.charge(2 * (1 + formula.to_string().len()), span)?;
        }
        let mut fact = Fact {
            identity: key.lem_pivot().is_some(),
            same: key.same(),
            key,
            directions,
            iff_views: iff::views(&formula),
            rule: None,
            scope,
            formula,
            origin,
            reason_span: None,
            span: span.clone(),
            support: vec![],
            cursor: 0,
            bindings: vec![],
            discharged: vec![],
            notices: vec![],
            said: None,
        };
        // Recording an input ID does not traverse that input's formula.
        // Bindings below separately charge its remaining support.
        let sources = fact.inputs();
        self.charge(1 + fact.formula.to_string().len() + sources.len(), span)?;
        // The report includes full named premises and private conditional
        // recipes used by public rows. Internal proof edges store only IDs.
        for w in &sources {
            if matches!(fact.origin, Origin::Application { .. })
                || (!fact.conditional() && self.facts[w.id].conditional())
            {
                self.charge(self.facts[w.id].formula.to_string().len(), span)?;
            }
        }
        let mut work = self.work;
        let Some(bindings) = self.bindings(scope, &sources, &mut work) else {
            return fail(
                "unsupported",
                span.clone(),
                "Could not bind proof inputs within the work limit",
            );
        };
        self.work = work;
        fact.support = bindings.support;
        fact.bindings = bindings.changed;
        fact.discharged = bindings.discharged;
        if self.duplicate_site(&fact)? {
            return Ok(());
        }
        match fact.origin {
            Origin::Assume => {
                fact.support.push(self.facts.len());
            }
            Origin::Opened { assumption, .. } => fact.cursor = self.facts[assumption].scope,
            Origin::Part { source, .. } => fact.cursor = self.facts[source].cursor,
            _ => {}
        }
        self.push_fact(fact);
        Ok(())
    }

    // Each new fact meets the existing path. Each new edge also sees old
    // facts. Results retain the last consumed edge, even through projections.
    pub(super) fn expand(&mut self, before: usize, prior_scopes: usize, span: &Span) -> Result<()> {
        let mut id = if prior_scopes == self.scopes.len() || self.scopes[prior_scopes].arm.is_some()
        {
            before
        } else {
            0
        };
        while id < self.facts.len() {
            self.charge(1, span)?;
            if id >= before && matches!(self.facts[id].formula, Formula::And(_)) {
                let scope = self.facts[id].scope;
                let parts: Vec<_> = self.facts[id]
                    .formula
                    .parts()
                    .into_iter()
                    .cloned()
                    .collect();
                for (ordinal, formula) in parts.into_iter().enumerate() {
                    self.record(
                        scope,
                        formula,
                        Origin::Part {
                            source: id,
                            ordinal,
                        },
                        span,
                    )?;
                }
            }
            if !self.facts[id].identity
                && matches!(
                    self.facts[id].formula,
                    Formula::Implies(..) | Formula::Iff(..)
                )
            {
                let start = if id < before { prior_scopes } else { 1 };
                self.open_fact(id, start, span)?;
            }
            id += 1;
        }
        Ok(())
    }

    fn open_fact(&mut self, source: usize, start: usize, span: &Span) -> Result<()> {
        let first = self.facts[source].cursor + 1;
        let width = match &self.facts[source].formula {
            Formula::Implies(head, _) => head.to_string().len(),
            f => f.to_string().len(),
        };
        self.charge(self.scopes.len().saturating_mul(width + 1), span)?;
        // An earlier match on this path leaves every later option open.
        // Retain its cursor even for an implication supplied after the opening.
        let mut consumed = vec![false; self.scopes.len()];
        let base = self.facts[source].scope;
        for edge in first..self.scopes.len() {
            if self.scopes[edge].arm.is_some() || self.scopes[edge].frame != self.scopes[base].frame
            {
                continue;
            }
            if consumed[self.scopes[edge].parent.unwrap()] {
                consumed[edge] = true;
                continue;
            }
            let Some(assumption) = self.scopes[edge].assumption else {
                continue;
            };
            let scope = edge.max(base);
            if !self.ancestor(edge.min(base), scope) {
                continue;
            }
            let Some(result) =
                iff::opened(&self.facts[source].formula, &self.facts[assumption].formula)
            else {
                continue;
            };
            consumed[edge] = true;
            if edge < start {
                continue;
            }
            // Reuse an existing flat proof in an equivalent context. A
            // sealed arm's body fails this test and needs a fresh use.
            if let Origin::Conditional { body, .. } = self.facts[source].origin {
                let mut work = self.work;
                let reuse = self.visible(&self.facts[body], scope, &mut work);
                self.work = work;
                match reuse {
                    Some(true) => continue,
                    None => {
                        return fail("unsupported", span.clone(), TOO_MUCH);
                    }
                    _ => {}
                }
            }
            self.record_opened(scope, result, (source, assumption), span)?;
        }
        Ok(())
    }

    // Opening only reads what the row and the supposition give together.
    // The judge says whether they do.
    pub(super) fn record_opened(
        &mut self,
        scope: usize,
        result: Formula<'a>,
        (source, assumption): (usize, usize),
        span: &Span,
    ) -> Result<()> {
        let Some(approval) = self.confirm(&[source, assumption], &result, span)? else {
            return Ok(());
        };
        let origin = Origin::Opened {
            source,
            assumption,
            approval,
        };
        self.record(scope, result, origin, span)
    }
}
