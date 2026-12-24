//! R-STEPS-11. Compute sets of eligible scopes from a single typed
//! application. Intersection requires witnesses in the SAME scope.
//! Keep every branch's own proof until the highest placements are known.
use super::*;
impl<'a> Proof<'a> {
    pub(super) fn highest(&self, eligible: &[bool]) -> Vec<usize> {
        self.scopes
            .iter()
            .enumerate()
            .filter_map(|(i, s)| {
                (eligible[i] && !s.parent.is_some_and(|p| eligible[p])).then_some(i)
            })
            .collect()
    }

    pub(super) fn cited(
        &mut self,
        instance: &Formula<'a>,
        span: &Span,
    ) -> Result<Vec<Option<Vec<Witness>>>> {
        self.charge(self.scopes.len() + self.facts.len(), span)?;
        self.charge(
            self.facts.len().saturating_mul(instance.to_string().len()),
            span,
        )?;
        let key = crate::key::Key::of(instance);
        let mut ids = self.query_fact(span, |f| f.key == key)?;
        if ids.iter().any(Option::is_none) {
            let projected = self.query_fact(span, |f| {
                f.key.projects(&key) || f.directions.binary_search(&key).is_ok()
            })?;
            for (hit, extra) in ids.iter_mut().zip(projected) {
                if hit.is_none() {
                    *hit = extra;
                }
            }
        }
        self.fill_discharges(&key, &mut ids, span)?;
        Ok(ids)
    }

    // R-STEPS-21. A two-valued interpretation cannot satisfy a
    // formula and its negation. Both proofs must meet at this use.
    pub(super) fn place_clash(&mut self, pivot: Formula<'a>, span: &Span) -> Result<()> {
        let positive = self.available(&pivot, span)?;
        let negative = self.available(&Formula::Not(Box::new(pivot.clone())), span)?;
        let eligible: Vec<_> = positive
            .iter()
            .zip(&negative)
            .map(|(x, y)| x.is_some() && y.is_some())
            .collect();
        if !eligible.contains(&true) {
            return fail(
                "open",
                span.clone(),
                format!("lnc needs both {pivot} and its negation in one scope"),
            );
        }
        for scope in self.highest(&eligible) {
            self.charge(pivot.to_string().len(), span)?;
            let witnesses = positive[scope]
                .iter()
                .chain(&negative[scope])
                .flatten()
                .cloned()
                .collect();
            self.record(
                scope,
                Formula::False,
                Origin::Clash {
                    pivot: pivot.clone(),
                    split: positive[scope].as_ref().unwrap().len(),
                    witnesses,
                },
                span,
            )?;
        }
        Ok(())
    }

    pub(super) fn place_replacement(
        &mut self,
        formula: &Formula<'a>,
        reason: &Atom<'a>,
        span: &Span,
    ) -> Result<Plans<'a>> {
        let Some(atom) = formula.atom() else {
            return fail(
                "unsupported",
                span.clone(),
                "Steps substitutes equals only in atoms",
            );
        };
        self.charge(self.scopes.len() + self.facts.len(), span)?;
        self.charge(
            self.facts
                .len()
                .saturating_mul(formula.to_string().len() + reason.to_string().len()),
            span,
        )?;
        let equations = self.query(span, |f| f.atom() == Some(reason))?;
        if equations.iter().all(Option::is_none) {
            return fail(
                "open",
                span.clone(),
                format!("Still need {reason} before using it"),
            );
        }
        let inputs = self.query(span, |f| {
            f.atom().is_some_and(|prior| {
                prior != reason && crate::replace::matches(prior, atom, reason)
            })
        })?;
        let eligible: Vec<_> = equations
            .iter()
            .zip(&inputs)
            .map(|(a, b)| a.is_some() && b.is_some())
            .collect();
        if !eligible.contains(&true) {
            return fail(
                "open",
                span.clone(),
                format!("No earlier fact gives {atom} by substitution with {reason}"),
            );
        }
        let mut plans = vec![];
        for scope in self.highest(&eligible) {
            let origin = Origin::Substitution {
                input: inputs[scope].as_ref().unwrap()[0].id,
                equation: equations[scope].as_ref().unwrap()[0].id,
            };
            plans.push((scope, origin));
        }
        Ok(plans)
    }
}

// An alternative in the cited clause can demand the opposite sign as
// a discharged premise. The scope layer alone checks the real binders.
// Keep separate witness lists even when two openings share one label.
impl<'a> Proof<'a> {
    pub(super) fn explicit_discharges(
        &mut self,
        scope: usize,
        reason: &Formula<'a>,
        span: &Span,
    ) -> Result<Vec<(Formula<'a>, Vec<Witness>)>> {
        use crate::key::Key;
        let mut result = vec![];
        if self.scopes.len() == 1 {
            return Ok(result);
        }
        let Key::Or(parts) = Key::of(reason) else {
            return Ok(result);
        };
        let mut work = self.work;
        for part in parts {
            let key = part.negated();
            let Some(hit) = self.discharge(scope, self.facts.len(), &key, 0, &mut work) else {
                return fail(
                    "unsupported",
                    span.clone(),
                    "Steps discharge work limit exceeded",
                );
            };
            if let Some(ids) = hit {
                result.push((key.formula(), ids));
            }
        }
        self.work = work;
        Ok(result)
    }
}
