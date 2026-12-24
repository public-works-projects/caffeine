//! R-STEPS-22. [Pfenning2023NaturalDeduction], pp. 4 and 12.
//! Discharge an actual earlier assumption at its own parent. A demand
//! selects a proof without adding a fact or changing the opening licence.
use super::*;

// K(A implies G) is the multiset union of the alternatives of not A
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
        let mut work = self.work;
        for (scope, hit) in hits.iter_mut().enumerate() {
            if hit.is_none() {
                *hit = self
                    .discharge(scope, self.facts.len(), target, Some(0), &mut work)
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

    pub(super) fn discharge(
        &self,
        scope: usize,
        end: usize,
        target: &Key,
        depth: Option<usize>,
        work: &mut usize,
    ) -> Option<Option<Vec<usize>>> {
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
            if !self.ancestor(edge.parent?, scope) {
                continue;
            }
            let head = &self.facts[a];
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
                    return Some(Some(vec![id, a]));
                }
            } else if let Some(depth) = depth
                && let Some(body) = residual(target, &negative)
            {
                // Each nested discharge consumes at least one alternative.
                // Match the reader's depth bound even for wide flat clauses.
                if depth >= 40 {
                    return None;
                }
                let mut d = self.demand(child, end, work)?;
                d.depth = Some(depth + 1);
                if let Some(mut ids) = d.formula(&body)? {
                    if !ids.contains(&a) {
                        ids.push(a);
                    }
                    return Some(Some(ids));
                }
            }
        }
        Some(None)
    }
}
