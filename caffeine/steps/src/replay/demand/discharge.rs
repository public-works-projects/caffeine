//! R-STEPS-22. [Pfenning2023NaturalDeduction], pp. 4 and 12.
//! Discharge an actual earlier assumption at its own parent. A demand
//! selects a proof without adding a fact or changing the opening licence.
use super::*;

// K(A implies G) is the set union of the alternatives of not A
// and G. An exact match with not A requires a refutation, handled below.
fn residual<'a>(target: &Key<'a>, negative: &Key<'a>) -> Option<Formula<'a>> {
    let rest = target.removed(negative)?;
    match rest.as_slice() {
        [one] => Some(one.formula()),
        _ => Some(Formula::Or(rest.into_iter().map(Key::formula).collect())),
    }
}

impl Proof<'_> {
    // A local citation needs either a real checked occurrence (tried
    // first) or a discharged proof. Structural weakening alone must not
    // invent a cited rule.
    pub(in crate::replay) fn fill_discharges(
        &mut self,
        target: &Key,
        hits: &mut Evidence,
        span: &Span,
    ) -> Result<()> {
        if let Key::Atom(sign, atom) = target {
            self.charge(self.scopes.len(), span)?;
            if !self
                .scopes
                .iter()
                .filter_map(|s| s.assumption)
                .any(|a| matches!(&self.facts[a].key, Key::Atom(s,b) if sign != s && b == atom))
            {
                return Ok(());
            }
        }
        let mut work = self.work;
        for (scope, hit) in hits.iter_mut().enumerate() {
            if hit.is_none() && self.scopes[scope].frame == self.active {
                *hit = self
                    .discharge(scope, self.facts.len(), target, 0, &mut work)
                    .ok_or_else(|| {
                        let mut error = self.exhausted();
                        error.span = span.clone();
                        error
                    })?;
            }
        }
        self.work = work;
        Ok(())
    }

    pub(in crate::replay) fn discharge(
        &self,
        scope: usize,
        end: usize,
        target: &Key,
        depth: usize,
        work: &mut usize,
    ) -> Option<Option<Vec<Witness>>> {
        if self.scopes.len() == 1 || matches!(target, Key::Or(v) if v.is_empty()) {
            return Some(None);
        }
        let size = target.formula().to_string().len();
        for (child, edge) in self.scopes.iter().enumerate().skip(1) {
            let a = edge.assumption?;
            if a >= end {
                break;
            }
            *work = work.checked_sub(1)?;
            if edge.arm.is_some()
                || edge.frame != self.scopes[scope].frame
                || !self.ancestor(edge.parent?, scope)
            {
                continue;
            }
            let head = &self.facts[a];
            if let Key::Atom(sign, atom) = target
                && !matches!(&head.key, Key::Atom(s, b) if s != sign && b == atom)
            {
                continue;
            }
            *work = work.checked_sub(size + head.formula.to_string().len())?;
            let negative = head.key.negated();
            if target == &negative {
                // Only a false actually checked here refutes this opening.
                // Never let a false at another scope meet a new demand.
                *work = work.checked_sub(end - a)?;
                if let Some(id) = (a..end).find(|&id| {
                    let f = &self.facts[id];
                    f.scope == child && matches!(&f.key, Key::Or(xs) if xs.is_empty())
                }) {
                    return Some(Some(discharge_at(rows(&[id]), a)));
                }
            } else if let Some(body) = residual(target, &negative) {
                // Each nested discharge consumes at least one alternative.
                // Match the reader's depth bound even for wide flat clauses.
                if depth >= 40 {
                    return None;
                }
                let mut d = self.demand(child, end, depth + 1, work);
                if let Some(ids) = d.formula(&body)? {
                    return Some(Some(discharge_at(ids, a)));
                }
            }
        }
        self.exchange(scope, end, target, work)
    }

    // R-STEPS-25. Discharge a real remaining input of an earlier proof,
    // even if it came before another still-needed hypothesis on that path.
    // No new opening or conditional is stored.
    fn exchange(
        &self,
        scope: usize,
        end: usize,
        target: &Key,
        work: &mut usize,
    ) -> Option<Option<Vec<Witness>>> {
        let context = &self.scopes[scope].context;
        let size = target.formula().to_string().len();
        *work = work.checked_sub(end)?;
        for (id, fact) in self.facts[..end].iter().enumerate() {
            *work = work.checked_sub(fact.support.len())?;
            if self.scopes[fact.scope].frame != self.scopes[scope].frame {
                continue;
            }
            let mut absent = fact
                .support
                .iter()
                .copied()
                .filter(|&a| !context.contains_key(&self.label(a)));
            let Some(a) = absent.next() else { continue };
            if absent.any(|b| self.label(a) != self.label(b)) {
                continue;
            }
            let head = &self.facts[a];
            if let Key::Atom(sign, atom) = target
                && !matches!(&head.key, Key::Atom(s, b) if s != sign && b == atom)
            {
                continue;
            }
            *work = work.checked_sub(size + head.formula.to_string().len())?;
            let negative = head.key.negated();
            let fits = if target == &negative {
                matches!(&fact.key, Key::Or(xs) if xs.is_empty())
            } else {
                residual(target, &negative).is_some_and(|body| Key::of(&body) == fact.key)
            };
            if fits {
                return Some(Some(discharge_at(rows(&[id]), a)));
            }
        }
        Some(None)
    }
}
