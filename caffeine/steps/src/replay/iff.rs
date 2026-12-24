//! R-STEPS-17. [Pfenning2023NaturalDeduction], pp. 3–5, implication and conjunction.
//! A checked equivalence licenses each direction at its own placement.
//! An equivalence goal requires both directions, with separate discharge.
use super::*;

pub(super) fn direction<'a>(left: &Formula<'a>, right: &Formula<'a>, reverse: bool) -> Formula<'a> {
    let (head, tail) = if reverse {
        (right, left)
    } else {
        (left, right)
    };
    Formula::Implies(Box::new(head.clone()), Box::new(tail.clone()))
}

impl<'a> Proof<'a> {
    // Only whole checked facts reach this queue. In particular, never
    // descend into the consequent of a retained implication here.
    pub(super) fn project_iff(&mut self, source: usize, span: &Span) -> Result<()> {
        let scope = self.facts[source].scope;
        for reverse in [false, true] {
            let Formula::Iff(left, right) = &self.facts[source].formula else {
                return Ok(());
            };
            if reverse && left == right {
                break;
            }
            let cost = left.to_string().len() + right.to_string().len();
            self.charge(cost, span)?;
            let Formula::Iff(left, right) = &self.facts[source].formula else {
                unreachable!()
            };
            let view = direction(left, right, reverse);
            self.record(scope, view, Origin::IffDirection { source, reverse }, span)?;
        }
        Ok(())
    }

    pub(super) fn place_equivalence(
        &mut self,
        formula: Formula<'a>,
        reason: &Formula<'a>,
        span: &Span,
    ) -> Result<()> {
        let Formula::Iff(left, right) = reason else {
            unreachable!()
        };
        let size = 1 + formula.to_string().len() + reason.to_string().len();
        self.charge(
            self.scopes.len() + self.facts.len().saturating_mul(size),
            span,
        )?;
        let equivalences = self.query(span, |f| f == reason)?;
        if equivalences.iter().all(Option::is_none) {
            return fail(
                "open",
                span.clone(),
                format!("Still need {reason} before using it"),
            );
        }
        let inputs = self.query(span, |f| {
            f != reason && crate::replace::equivalent(f, &formula, left, right)
        })?;
        let eligible: Vec<_> = equivalences
            .iter()
            .zip(&inputs)
            .map(|(a, b)| a.is_some() && b.is_some())
            .collect();
        if !eligible.contains(&true) {
            return fail(
                "open",
                span.clone(),
                format!(
                    "No earlier fact in the same scope gives {formula} by replacement with {reason}"
                ),
            );
        }
        for scope in self.highest(&eligible) {
            let origin = Origin::Equivalence {
                input: inputs[scope].as_ref().unwrap()[0],
                equivalence: equivalences[scope].as_ref().unwrap()[0],
                via: inputs[scope].as_ref().unwrap()[1..]
                    .iter()
                    .chain(&equivalences[scope].as_ref().unwrap()[1..])
                    .copied()
                    .collect(),
            };
            self.record(scope, formula.clone(), origin, span)?;
        }
        Ok(())
    }
}
