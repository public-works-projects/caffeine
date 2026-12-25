//! R-STEPS-17. [Pfenning2023NaturalDeduction], pp. 3–5, implication and conjunction.
//! Both directions of a checked equivalence have the same source row.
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

// Preserve the authored syntax of the former projections. The Wide
// checker can inspect them, but their evidence is always the whole iff.
pub(super) fn views<'a>(formula: &Formula<'a>) -> Vec<Formula<'a>> {
    let Formula::Iff(left, right) = formula else {
        return vec![];
    };
    let mut views = vec![direction(left, right, false)];
    if left != right {
        views.push(direction(left, right, true));
    }
    views
}

impl<'a> Fact<'a> {
    pub(super) fn views(&self) -> impl Iterator<Item = &Formula<'a>> {
        std::iter::once(&self.formula).chain(&self.iff_views)
    }
}

fn signed<'p, 'a>(mut formula: &'p Formula<'a>) -> (&'p Formula<'a>, bool) {
    let mut positive = true;
    while let Formula::Not(inner) = formula {
        positive = !positive;
        formula = inner;
    }
    (formula, positive)
}

pub(super) fn licences(direction: &Formula, head: &Formula) -> bool {
    matches!(direction, Formula::Implies(side, _) if signed(side).0 == signed(head).0)
        && direction.lem_pivot().is_none()
}

// A signed assumption selects one side of a whole checked equivalence.
// Only an exact antecedent opens an ordinary implication, as before.
pub(super) fn opened<'a>(formula: &Formula<'a>, head: &Formula<'a>) -> Option<Formula<'a>> {
    match formula {
        Formula::Implies(condition, tail) if **condition == *head => Some((**tail).clone()),
        Formula::Iff(left, right) => {
            let (assumption, sign) = signed(head);
            for (side, other) in [(left, right), (right, left)] {
                let (base, positive) = signed(side);
                if base == assumption {
                    let (goal, other_positive) = signed(other);
                    let result = goal.clone();
                    return Some(if (sign == positive) == other_positive {
                        result
                    } else {
                        Formula::Not(Box::new(result))
                    });
                }
            }
            None
        }
        _ => None,
    }
}

impl<'a> Proof<'a> {
    pub(super) fn place_equivalence(
        &mut self,
        formula: &Formula<'a>,
        reason: &Formula<'a>,
        span: &Span,
    ) -> Result<Plans<'a>> {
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
        let inputs = self.query_fact(span, |fact| {
            fact.views()
                .any(|f| f != reason && crate::replace::equivalent(f, formula, left, right))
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
        let mut plans = vec![];
        for scope in self.highest(&eligible) {
            let origin = Origin::Equivalence {
                input: inputs[scope].as_ref().unwrap()[0].id,
                equivalence: equivalences[scope].as_ref().unwrap()[0].id,
            };
            plans.push((scope, origin));
        }
        Ok(plans)
    }
}

// R-STEPS-34. [Gentzen1935I] §II.2.21, [Pfenning2023NaturalDeduction]
// §§3–5 and p. 12. Project the selected direction. For the second,
// assume ¬P and R, apply R → P, refute R, then discharge ¬P.
// The author chooses orientation, never the source's visibility.
impl<'a> Proof<'a> {
    pub(super) fn unpack(
        &mut self,
        book: &Book<'a>,
        formula: Formula<'a>,
        span: &Span,
    ) -> Result<()> {
        let Formula::Iff(left, right) = &formula else {
            return fail("invalid", span.clone(), "Expected an iff after unpack");
        };
        book.signature
            .formula(&formula, &book.specs[self.name].params, span)?;
        let citation = formula.to_string();
        self.charge(self.facts.len().saturating_mul(1 + citation.len()), span)?;
        let hits = self.query(span, |f| {
            matches!(f, Formula::Iff(a, b)
                if (a == left && b == right) || (a == right && b == left))
        })?;
        let eligible: Vec<_> = hits.iter().map(Option::is_some).collect();
        if !eligible.contains(&true) {
            return fail(
                "open",
                span.clone(),
                format!("First establish {formula} in this scope"),
            );
        }
        let positive = direction(left, right, false);
        let negative = Formula::Implies(
            Box::new(Formula::Not(left.clone())),
            Box::new(Formula::Not(right.clone())),
        );
        for scope in self.highest(&eligible) {
            for output in [&positive, &negative] {
                let origin = Origin::Selected {
                    reading: "unpack",
                    citation: citation.clone(),
                    cited: hits[scope].clone().unwrap(),
                    partners: vec![],
                    premise_rebinding: None,
                };
                self.record(scope, output.clone(), origin, span)?;
            }
        }
        Ok(())
    }
}
