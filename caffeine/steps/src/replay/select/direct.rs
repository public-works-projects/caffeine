//! R-STEPS-28. [CruzFilipeEtAl2016], §2. A unit cut closes with its
//! marked premise and one original binary clause. Retain both sources.
use super::*;
use crate::wide::units::Units;

impl<'a> LineCheck<'_, 'a> {
    pub(super) fn direct(
        &mut self,
        proof: &Proof<'a>,
        visible: &[usize],
    ) -> Result<Option<wide::Report>> {
        let reason = Key::of(self.reason);
        let goal = Key::of(self.target);
        if matches!(self.citation, Citation::Rule(_)) {
            return self.named(proof, visible, &goal);
        }
        let Key::Atom(sign, atom) = reason else {
            return Ok(None);
        };
        let premise = (sign, atom);
        let Some(cited) = self.unit(proof, visible, &premise)? else {
            // A local atomic reason must be an original unit before
            // it can be marked. Definitions cannot supply the mark.
            return Ok(Some(wide::Report {
                prior: vec![],
                verdict: Verdict::Absent,
            }));
        };
        if !proof.facts[visible[cited]]
            .formula
            .parts()
            .iter()
            .all(|f| simple_clause(f))
        {
            return Ok(None);
        }
        let Key::Atom(sign, atom) = goal else {
            return Ok(None);
        };
        let conclusion = (sign, atom);
        let opposite = (!premise.0, premise.1);
        // An opposite unit is seeded before the denial propagates.
        // The full checker must retain its proof in that case.
        if self.unit(proof, visible, &opposite)?.is_some() {
            return Ok(None);
        }
        let mut partner = None;
        for (index, &id) in visible.iter().enumerate() {
            let fact = &proof.facts[id];
            self.charge_direct(1 + fact.formula.to_string().len())?;
            if fact
                .views()
                .any(|view| Units::binary(view, &opposite, &conclusion))
            {
                partner = Some(index);
                break;
            }
        }
        let Some(partner) = partner else {
            return Ok(None);
        };
        if !proof.facts[visible[partner]]
            .formula
            .parts()
            .iter()
            .all(|f| simple_clause(f))
        {
            return Ok(None);
        }
        let prior = self.unit(proof, visible, &conclusion)?.map(|i| visible[i]);
        Ok(Some(wide::Report {
            prior: prior.into_iter().collect(),
            verdict: Verdict::Proven {
                cited: vec![cited],
                partners: vec![partner],
            },
        }))
    }

    fn named(
        &mut self,
        proof: &Proof<'a>,
        visible: &[usize],
        goal: &Key<'a>,
    ) -> Result<Option<wide::Report>> {
        let Formula::Implies(head, tail) = self.reason else {
            return Ok(None);
        };
        let Key::Atom(sign, atom) = Key::of(head) else {
            return Ok(None);
        };
        let premise = (sign, atom);
        let Key::Atom(sign, atom) = goal else {
            return Ok(None);
        };
        let conclusion = (*sign, atom.clone());
        if premise.1 == conclusion.1 || Key::of(tail) != *goal {
            return Ok(None);
        }
        let Some(partner) = self.unit(proof, visible, &premise)? else {
            return Ok(None);
        };
        if !proof.facts[visible[partner]]
            .formula
            .parts()
            .iter()
            .all(|f| simple_clause(f))
        {
            return Ok(None);
        }
        let prior = self.unit(proof, visible, &conclusion)?.map(|i| visible[i]);
        Ok(Some(wide::Report {
            prior: prior.into_iter().collect(),
            verdict: Verdict::Proven {
                cited: vec![],
                partners: vec![partner],
            },
        }))
    }

    fn charge_direct(&mut self, cost: usize) -> Result<()> {
        match self.budget.charge(cost) {
            Some(()) => Ok(()),
            None => fail("unsupported", self.span.clone(), LIMIT),
        }
    }

    fn unit(
        &mut self,
        proof: &Proof<'a>,
        visible: &[usize],
        literal: &(bool, Atom<'a>),
    ) -> Result<Option<usize>> {
        for (index, &id) in visible.iter().enumerate() {
            let fact = &proof.facts[id];
            let cost = if fact.units.get().is_some() {
                1
            } else {
                1 + fact.formula.to_string().len()
            };
            self.charge_direct(cost)?;
            let units = fact.units.get_or_init(|| Units::views(fact.views()));
            if units.contains(literal) {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }
}

// Only single products can occur in these sources. If the old
// compiler had too few clause slots to publish any of them, it could
// not even compile the atomic cut and the marked reason afterwards.
// Fall back when the first qualifying occurrence could have been
// skipped by CNF product preflight while still leaving room to prove.
fn simple_clause(f: &Formula) -> bool {
    fn literal(f: &Formula) -> bool {
        match f {
            Formula::Not(g) => literal(g),
            Formula::Atomic(_) => true,
            _ => false,
        }
    }
    match f {
        Formula::Or(parts) => parts.iter().all(literal),
        Formula::Implies(a, b) => literal(a) && literal(b),
        _ => literal(f),
    }
}
