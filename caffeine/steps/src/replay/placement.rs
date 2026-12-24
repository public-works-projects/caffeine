//! R-STEPS-11. Compute sets of eligible scopes from a single typed
//! application. Intersection requires witnesses in the SAME scope.
//! Keep every branch's own proof until the highest placements are known.
use super::*;
use crate::structural::requirements;

type Evidence = Vec<Option<Vec<usize>>>;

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

    pub(super) fn place_application(
        &mut self,
        formula: Formula<'a>,
        instance: &Formula<'a>,
        rule: Option<Term<'a>>,
        span: &Span,
    ) -> Result<()> {
        self.charge(self.scopes.len() + self.facts.len(), span)?;
        let mut eligible = vec![true; self.scopes.len()];
        let local = if rule.is_none() {
            self.charge(
                self.facts.len().saturating_mul(instance.to_string().len()),
                span,
            )?;
            let ids = self.query(span, |f| f == instance)?;
            if ids.iter().all(Option::is_none) {
                return fail(
                    "open",
                    span.clone(),
                    format!("Still need {instance} before using it"),
                );
            }
            if formula == *instance {
                return fail(
                    "invalid",
                    span.clone(),
                    "Remove at least one condition from the cited implication",
                );
            }
            for (present, id) in eligible.iter_mut().zip(&ids) {
                *present = id.is_some()
            }
            ids
        } else {
            vec![]
        };
        self.commit_application(formula, instance, rule, span, eligible, local)
    }

    fn commit_application(
        &mut self,
        formula: Formula<'a>,
        instance: &Formula<'a>,
        rule: Option<Term<'a>>,
        span: &Span,
        mut eligible: Vec<bool>,
        local: Evidence,
    ) -> Result<()> {
        let label = rule
            .as_ref()
            .map_or_else(|| instance.to_string(), ToString::to_string);
        let mut inputs = vec![];
        for needed in requirements(instance, &formula, &label, span)? {
            let hits = self.available(needed, span)?;
            if hits.iter().all(Option::is_none) {
                return fail("open", span.clone(), format!("{label} needs {needed}"));
            }
            for (present, hit) in eligible.iter_mut().zip(&hits) {
                *present &= hit.is_some()
            }
            if !eligible.contains(&true) {
                return fail(
                    "open",
                    span.clone(),
                    format!("{label} needs {needed} together with its other premises in one scope"),
                );
            }
            inputs.push((std::rc::Rc::new(needed.clone()), hits));
        }
        let sites = self.highest(&eligible);
        let bytes = label.len()
            + inputs
                .iter()
                .map(|(f, _)| f.to_string().len())
                .sum::<usize>();
        self.charge(bytes.saturating_mul(sites.len()), span)?;
        for scope in sites {
            let premises = inputs
                .iter_mut()
                .map(|(needed, hits)| Premise {
                    needed: needed.clone(),
                    witnesses: hits[scope].take().unwrap(),
                })
                .collect();
            let origin = match &rule {
                Some(reason) => Origin::Application {
                    reason: reason.clone(),
                    premises,
                },
                None => Origin::Implication {
                    source: local[scope].as_ref().unwrap()[0],
                    via: local[scope].as_ref().unwrap()[1..].to_vec(),
                    premises,
                },
            };
            self.record(scope, formula.clone(), origin, span)?;
        }
        Ok(())
    }

    pub(super) fn place_replacement(
        &mut self,
        formula: Formula<'a>,
        reason: &Atom<'a>,
        span: &Span,
    ) -> Result<()> {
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
        for scope in self.highest(&eligible) {
            let origin = Origin::Substitution {
                input: inputs[scope].as_ref().unwrap()[0],
                equation: equations[scope].as_ref().unwrap()[0],
                via: inputs[scope].as_ref().unwrap()[1..]
                    .iter()
                    .chain(&equations[scope].as_ref().unwrap()[1..])
                    .copied()
                    .collect(),
            };
            self.record(scope, formula.clone(), origin, span)?;
        }
        Ok(())
    }
}
