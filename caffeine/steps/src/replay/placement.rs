//! R-STEPS-11. Compute sets of eligible scopes from a single typed
//! application. Intersection requires witnesses in the SAME scope.
//! Keep every branch's own proof until the highest placements are known.
use super::*;
use crate::structural::requirements;

pub(super) type Evidence = Vec<Option<Vec<usize>>>;

pub(super) enum Citation<'p, 'a> {
    Rule(Term<'a>),
    Local(&'p [Option<Vec<usize>>]),
    Lem(&'p str),
}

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

    pub(super) fn cited(&mut self, instance: &Formula<'a>, span: &Span) -> Result<Evidence> {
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

    pub(super) fn applications(
        &mut self,
        formula: &Formula<'a>,
        instance: &Formula<'a>,
        citation: Citation<'_, 'a>,
        span: &Span,
    ) -> Result<Plans<'a>> {
        let mut eligible = vec![true; self.scopes.len()];
        let label = match &citation {
            Citation::Rule(reason) => reason.to_string(),
            Citation::Lem(label) => label.to_string(),
            Citation::Local(ids) => {
                if formula == instance {
                    return fail(
                        "invalid",
                        span.clone(),
                        "Use a different written form or remove a justified alternative",
                    );
                }
                for (present, id) in eligible.iter_mut().zip(*ids) {
                    *present = id.is_some()
                }
                instance.to_string()
            }
        };
        let mut inputs = vec![];
        for needed in requirements(instance, formula, &label, span)? {
            let hits = self.available(&needed, span)?;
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
            inputs.push((std::rc::Rc::new(needed), hits));
        }
        let sites = self.highest(&eligible);
        let bytes = label.len()
            + inputs
                .iter()
                .map(|(f, _)| f.to_string().len())
                .sum::<usize>();
        self.charge(bytes.saturating_mul(sites.len()), span)?;
        let mut plans = vec![];
        for scope in sites {
            let premises: Vec<_> = inputs
                .iter_mut()
                .map(|(needed, hits)| Premise {
                    needed: needed.clone(),
                    witnesses: hits[scope].take().unwrap(),
                })
                .collect();
            let origin = match &citation {
                Citation::Rule(reason) => Origin::Application {
                    reason: reason.clone(),
                    premises,
                },
                Citation::Lem(_) => Origin::Selected {
                    reading: if premises.is_empty() {
                        "lem"
                    } else {
                        "residual"
                    },
                    citation: label.clone(),
                    cited: vec![],
                    partners: premises.into_iter().map(|p| p.witnesses).collect(),
                },
                Citation::Local(local) => Origin::Implication {
                    citation: label.clone(),
                    residual: matches!(instance, Formula::Or(_)) && !premises.is_empty(),
                    source: local[scope].as_ref().unwrap()[0],
                    via: local[scope].as_ref().unwrap()[1..].to_vec(),
                    premises,
                },
            };
            plans.push((scope, origin));
        }
        Ok(plans)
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
                .copied()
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
                input: inputs[scope].as_ref().unwrap()[0],
                equation: equations[scope].as_ref().unwrap()[0],
            };
            plans.push((scope, origin));
        }
        Ok(plans)
    }
}
