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

    // Comparing with a row that starts differently ends at once.
    pub(super) fn scan(&self, rows: Option<&[usize]>, wanted: &Formula) -> usize {
        let size = wanted.to_string().len();
        let alike = |fact: &&Fact| match (&fact.formula, wanted) {
            (Formula::Atomic(a), Formula::Atomic(b)) => match (a, b) {
                (Atom::Predicate(a), Atom::Predicate(b)) => a.name == b.name,
                (a, b) => std::mem::discriminant(a) == std::mem::discriminant(b),
            },
            (Formula::Atomic(_), _) | (_, Formula::Atomic(_)) => false,
            _ => true,
        };
        let (all, alike) = match rows {
            Some(rows) => {
                let facts = rows.iter().map(|&id| &self.facts[id]);
                (rows.len(), facts.filter(alike).count())
            }
            None => (self.facts.len(), self.facts.iter().filter(alike).count()),
        };
        all.saturating_add(alike.saturating_mul(size))
    }

    pub(super) fn cited(
        &mut self,
        instance: &Formula<'a>,
        span: &Span,
    ) -> Result<Vec<Option<Vec<Witness>>>> {
        self.charge(self.scopes.len() + self.facts.len(), span)?;
        self.charge(self.scan(None, instance), span)?;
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
        // Do not manufacture a citation for an identity by discharging
        // an opening against itself. With no actual row it must still
        // pass the ordinary truth-by-form and participation checks.
        if key.lem_pivot().is_none() {
            self.fill_discharges(&key, &mut ids, span)?;
        }
        Ok(ids)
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
        let wanted = Formula::Atomic(reason.clone());
        self.charge(self.scan(None, formula) + self.scan(None, &wanted), span)?;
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
