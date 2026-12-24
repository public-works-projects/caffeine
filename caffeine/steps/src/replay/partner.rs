//! R-STEPS-24. [Pfenning2023NaturalDeduction] p. 4. Exchange which
//! premise is written, keeping the elimination and its evidence fixed.
//! Never ask demand to prove a hypothetical implication by weakening.
use super::select::Site;
use super::*;
use crate::key::Key;
use crate::replace::{equivalent, grouped, matches};
use crate::structural::requirements;

impl<'a> Site<'_, 'a> {
    pub(super) fn partner(&mut self) -> Result<Option<Origin<'a>>> {
        let size = 1 + self.reason.to_string().len() + self.target.to_string().len();
        self.proof
            .charge(self.proof.facts.len().saturating_mul(size), self.span)?;
        let reason = Key::of(self.reason);
        let target = Key::of(self.target);
        if matches!(&target,Key::Or(v) if v.is_empty()) {
            let opposite = reason.negated().formula();
            if let Some(ids) = self.support(self.scope, &opposite)? {
                return Ok(Some(self.selected(
                    "clash",
                    self.reason.to_string(),
                    vec![ids],
                )));
            }
            self.issue.get_or_insert_with(|| {
                format!("A clash needs {opposite} with {} in one scope", self.reason)
            });
            return Ok(None);
        }
        let mut visible = vec![];
        let mut work = self.proof.work;
        for (id, f) in self.proof.facts.iter().enumerate() {
            let Some(ok) = self.proof.visible(f, self.scope, &mut work) else {
                return fail(
                    "unsupported",
                    self.span.clone(),
                    "Steps partner work limit exceeded",
                );
            };
            if ok {
                visible.push(id)
            }
        }
        self.proof.work = work;
        visible.sort_by_key(|&i| {
            let src = self.proof.facts[i].scope;
            (!self.proof.ancestor(src, self.scope), src)
        });
        for &id in &visible {
            if let Some(groups) = self.apply(id, &reason, &target)? {
                return Ok(Some(self.selected(
                    "premise",
                    self.reason.to_string(),
                    groups,
                )));
            }
        }
        if let Some(result) = self.replacement(&visible) {
            return Ok(Some(result));
        }
        self.child(&reason)
    }

    fn apply(
        &mut self,
        id: usize,
        reason: &Key,
        target: &Key<'a>,
    ) -> Result<Option<Vec<Vec<Witness>>>> {
        let size = self.proof.facts[id].formula.to_string().len();
        self.proof.charge(size, self.span)?;
        let fact = &self.proof.facts[id];
        let mut candidates = vec![];
        // Preserve authored forward uses, including a projection of the consequent.
        if matches!(fact.formula, Formula::Implies(..))
            && let Ok(mut slots) = requirements(&fact.formula, self.target, &"partner", self.span)
            && let Some(index) = slots.iter().position(|slot| Key::of(slot) == *reason)
        {
            slots.remove(index);
            candidates.push(slots);
        }
        let negative = reason.negated();
        for key in fact.clauses() {
            let Some(mut removed) = key.removed(target) else {
                continue;
            };
            if let Key::Or(parts) = &negative {
                // A conjunctive citation can fill a whole antecedent.
                if removed.iter().copied().eq(parts) {
                    return Ok(Some(vec![rows(&[id])]));
                }
            } else if let Some(index) = removed.iter().position(|&x| *x == negative) {
                removed.remove(index);
                let slots = removed.into_iter().map(|k| k.negated().formula()).collect();
                if candidates.first() != Some(&slots) {
                    candidates.push(slots)
                }
            }
        }
        for slots in candidates {
            if let Some(groups) = self.remaining(id, slots)? {
                return Ok(Some(groups));
            }
        }
        Ok(None)
    }

    fn remaining(
        &mut self,
        id: usize,
        slots: Vec<Formula<'a>>,
    ) -> Result<Option<Vec<Vec<Witness>>>> {
        let mut groups = vec![rows(&[id])];
        for slot in slots {
            let Some(ids) = self.support(self.scope, &slot)? else {
                self.issue.get_or_insert_with(|| {
                    format!(
                        "{} also needs {slot} in this scope",
                        self.proof.facts[id].formula
                    )
                });
                return Ok(None);
            };
            groups.push(ids);
        }
        Ok(Some(groups))
    }

    // The comparison key cannot supply a syntactic replacement site.
    // Both input and rewriting equation must be actual rows.
    fn replacement(&self, visible: &[usize]) -> Option<Origin<'a>> {
        let &input = visible
            .iter()
            .find(|&&i| grouped(&self.proof.facts[i].formula, self.reason))?;
        for &id in visible {
            let candidate = &self.proof.facts[id].formula;
            if grouped(candidate, self.reason) {
                continue;
            }
            let reading = match (candidate, self.reason.atom(), self.target.atom()) {
                (Formula::Atomic(eq @ Atom::Equal(..)), Some(before), Some(after))
                    if matches(before, after, eq) =>
                {
                    "substitution"
                }
                (Formula::Iff(left, right), _, _)
                    if equivalent(self.reason, self.target, left, right) =>
                {
                    "equivalence"
                }
                _ => continue,
            };
            return Some(Origin::Selected {
                reading,
                citation: self.reason.to_string(),
                cited: rows(&[input]),
                partners: vec![rows(&[id])],
            });
        }
        None
    }

    // Discharge only a real opening of the cited premise. No premise
    // may borrow its own proof from inside this child.
    fn child(&mut self, reason: &Key) -> Result<Option<Origin<'a>>> {
        self.proof.charge(self.proof.scopes.len(), self.span)?;
        for child in 1..self.proof.scopes.len() {
            let edge = &self.proof.scopes[child];
            if edge.parent != Some(self.scope) {
                continue;
            }
            let a = edge.assumption.unwrap();
            if self.proof.facts[a].key != *reason {
                continue;
            }
            if let Some(ids) = self.arm_support(child, a)? {
                let mut work = self.proof.work;
                let Some(inputs) = self.proof.bindings(child, &ids, &mut work) else {
                    return fail(
                        "unsupported",
                        self.span.clone(),
                        "Steps partner binding limit exceeded",
                    );
                };
                self.proof.work = work;
                if !inputs.support.contains(&a) {
                    continue;
                }
                return Ok(Some(self.selected(
                    "discharge",
                    self.reason.to_string(),
                    vec![discharge_at(ids, a)],
                )));
            }
        }
        Ok(None)
    }
}
