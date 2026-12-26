//! R-STEPS-35. [Gentzen1935I] §II.2.21, [Pfenning2023NaturalDeduction]
//! §§3–5. Each actual subproof supplies its implication to the enclosing
//! context. A private occurrence goes through the same lookup, Wide,
//! support checks and licences as a written implication.
use super::*;
use std::cmp::Ordering;

/// A formula with its groups as the author wrote them, since a replacement
/// goes by these.
pub(super) struct Grouped<'a>(Formula<'a>);

impl Ord for Grouped<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.grouped_cmp(&other.0)
    }
}

impl PartialOrd for Grouped<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Grouped<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Grouped<'_> {}

impl Fact<'_> {
    pub fn conditional(&self) -> bool {
        matches!(self.origin, Origin::Conditional { .. })
    }

    /// A line that states something, not a supposition or what that opens.
    pub(super) fn written(&self) -> bool {
        matches!(
            self.origin,
            Origin::Selected { .. } | Origin::Application { .. } | Origin::Refl(_)
        )
    }
}

impl<'a> Proof<'a> {
    pub fn path(&self, child: usize) -> Formula<'a> {
        let guards = &self.scopes[child].arm.as_ref().unwrap().guards;
        if let [a] = guards.as_slice() {
            return self.facts[*a].formula.clone();
        }
        Formula::And(
            guards
                .iter()
                .map(|&a| self.facts[a].formula.clone())
                .collect(),
        )
    }

    /// How many headings a row says before what a line says. A line itself
    /// has none, and opening a row takes one away.
    pub(super) fn headings(&self, id: usize) -> usize {
        match self.facts[id].origin {
            Origin::Conditional { body, ref guards } => {
                let again = |&a: &usize| self.scopes[self.facts[a].scope].again.is_some();
                usize::from(!guards.iter().any(again)) + self.headings(body)
            }
            Origin::Opened { source, .. } => self.headings(source).saturating_sub(1),
            _ => 0,
        }
    }

    // The end of an arm freezes its evidence *before* its implications
    // are published. No later parent input can complete that arm.
    pub fn seal(&mut self, span: Span) -> Result<()> {
        let frame = self.active;
        let scope = &self.scopes[frame];
        let first = scope.assumption.unwrap();
        let end = self.facts.len();
        let count = self.private_count;
        self.charge(end - first, &span)?;
        for id in first..end {
            if self.facts[id].scope == frame
                && let Err(e) = self.ascend(id, true, &span)
            {
                self.truncate_facts(end);
                self.private_count = count;
                self.conditionals.retain(|_, id| *id < end);
                return Err(e);
            }
        }
        let scope = &mut self.scopes[frame];
        let arm = scope.arm.as_mut().unwrap();
        arm.end = Some(end);
        arm.body_span.end = span.end;
        let parent = scope.parent.unwrap();
        self.active = self.scopes[parent].frame;
        Ok(())
    }

    pub(super) fn publish_conditionals(&mut self, first: usize, span: &Span) -> Result<()> {
        // Ascend only after the entire line has passed. Never feed a
        // consequence back into its own opening or placement search.
        for id in first..self.facts.len() {
            self.ascend(id, false, span)?;
        }
        Ok(())
    }

    fn ascend(&mut self, mut body: usize, mut sealing: bool, span: &Span) -> Result<()> {
        // Bare binders and their projections are not authored results.
        // Feeding G → G₁ back to Wide can make an idle G₂ citation appear useful.
        if matches!(self.facts[body].origin, Origin::Assume)
            || matches!(self.facts[body].origin, Origin::Part{source,..} if matches!(self.facts[source].origin,Origin::Assume))
        {
            return Ok(());
        }
        let mut child = self.facts[body].scope;
        while let Some(parent) = self.scopes[child].parent {
            let (head, guards) = if let Some(arm) = &self.scopes[child].arm {
                if !sealing {
                    break;
                }
                (self.path(child), arm.guards.clone())
            } else {
                let a = self.scopes[child].assumption.unwrap();
                (self.facts[a].formula.clone(), vec![a])
            };
            // Reconstructing a just-opened parent arrow gives exactly
            // its existing occurrence. Avoid a redundant chain of copies.
            if let Origin::Opened { source, .. } = self.facts[body].origin
                && self.facts[source].scope == parent
                && matches!(&self.facts[source].formula, Formula::Implies(h,_) if **h == head)
            {
                break;
            }
            let result =
                Formula::Implies(Box::new(head), Box::new(self.facts[body].formula.clone()));
            self.record(parent, result, Origin::Conditional { body, guards }, span)?;
            // Identical offers with the same free binders add no new use.
            // Keep each arm's own body for explicit covers.
            let id = self.facts.len() - 1;
            let fact = &self.facts[id];
            let formula = Grouped(fact.formula.clone());
            let index = (parent, formula, fact.support.clone());
            if self.conditionals.contains_key(&index) {
                self.truncate_facts(id);
                break;
            }
            self.conditionals.insert(index, id);
            self.private_count += 1;
            body = self.facts.len() - 1;
            child = parent;
            sealing = false;
        }
        Ok(())
    }
}
