//! R-STEPS-17. [Pfenning2023NaturalDeduction], pp. 3–5, implication and conjunction.
//! Both directions of a checked equivalence have the same source row.
//! An equivalence goal requires both directions, with separate discharge.
use super::*;
use caffeine_language::key::Key;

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
    /// What each supposition would open here, by the key that the judge
    /// gives it. `not B implies not A` opens under A too, as `A implies B`
    /// does. Plain arrows stay positive: `A implies B` is idle under `not B`.
    pub(super) fn ways(&self) -> Vec<(Key<'a>, Formula<'a>)> {
        let formula = bare(&self.formula);
        let (left, right) = match formula {
            Formula::Implies(left, right) | Formula::Iff(left, right) => (left, right),
            _ => return vec![],
        };
        let [first, second] = [left, right].map(|side| Key::of(side).same());
        let mut ways = vec![(first.clone(), (**right).clone())];
        let iff = matches!(formula, Formula::Iff(..));
        if iff || matches!(bare(right), Formula::Not(_)) {
            ways.push((second.negated(), denied(left)));
        }
        if iff {
            ways.extend([(second, (**left).clone()), (first.negated(), denied(right))]);
        }
        ways
    }

    pub(super) fn views(&self) -> impl Iterator<Item = &Formula<'a>> {
        std::iter::once(&self.formula).chain(&self.iff_views)
    }
}

// Two negations say nothing.
fn bare<'p, 'a>(mut formula: &'p Formula<'a>) -> &'p Formula<'a> {
    while let Formula::Not(inner) = formula
        && let Formula::Not(inner) = inner.as_ref()
    {
        formula = inner;
    }
    formula
}

pub(super) fn denied<'a>(formula: &Formula<'a>) -> Formula<'a> {
    match formula {
        Formula::Not(inner) => (**inner).clone(),
        formula => Formula::Not(Box::new(formula.clone())),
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

// R-STEPS-34. [Gentzen1935I] §II.2.21, [Pfenning2023NaturalDeduction]
// §§3–5 and p. 12. Project the selected direction. For the second,
// assume ¬P and R, apply R → P, refute R, then discharge ¬P.
// The author chooses orientation, never the source's visibility.
impl<'a> Proof<'a> {
    // R-STEPS-11. The outermost of the scopes that qualify, on each path.
    fn highest(&self, eligible: &[bool]) -> Vec<usize> {
        self.scopes
            .iter()
            .enumerate()
            .filter_map(|(i, s)| {
                (eligible[i] && !s.parent.is_some_and(|p| eligible[p])).then_some(i)
            })
            .collect()
    }

    // For every open scope, the first visible row written like this.
    fn stated(
        &mut self,
        span: &Span,
        written: impl Fn(&Formula) -> bool,
    ) -> Result<Vec<Option<usize>>> {
        let hits = self.facts.iter().enumerate();
        let hits: Vec<_> = hits.filter(|(_, f)| written(&f.formula)).collect();
        let hits: Vec<_> = hits.into_iter().map(|(id, _)| id).collect();
        let mut found = vec![None; self.scopes.len()];
        for (scope, found) in found.iter_mut().enumerate() {
            if self.scopes[scope].frame == self.active {
                let ids = self.rows_at(scope, &hits, span)?.into_iter();
                *found = ids
                    .min_by_key(|row| (row.away, row.scope, row.id))
                    .map(|row| row.id);
            }
        }
        Ok(found)
    }

    pub(super) fn unpack(
        &mut self,
        book: &Book<'a>,
        formula: &Formula<'a, Word<'a>>,
        span: &Span,
    ) -> Result<()> {
        let Formula::Iff(left, right) = formula else {
            return fail("invalid", span.clone(), "Expected an iff after unpack");
        };
        let locals = &book.specs[self.name].params;
        let side = |side| book.signature.formula(side, locals, span).map(Box::new);
        let (left, right) = (&side(left)?, &side(right)?);
        let formula = Formula::Iff(left.clone(), right.clone());
        let citation = formula.to_string();
        self.charge(self.facts.len().saturating_mul(1 + citation.len()), span)?;
        let hits = self.stated(span, |f| {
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
                let source = hits[scope].expect("an eligible scope");
                let Some(approval) = self.confirm(&[source], output, span)? else {
                    return fail(
                        "open",
                        span.clone(),
                        format!("{output} does not follow from {formula}"),
                    );
                };
                let origin = Origin::Selected {
                    reading: "unpack",
                    citation: citation.clone(),
                    cited: rows(&[source]),
                    partners: vec![],
                    approval,
                };
                self.record(scope, output.clone(), origin, span)?;
            }
        }
        Ok(())
    }
}
