//! R-ARITH-05. Exact single-divisor reduction for an editable scale step.
//! [CoxLittleOShea2015], Ideals, Varieties, and Algorithms, 4th ed.,
//! Ch. 2, §§2–3. Adapt leading-term cancellation to integer coefficients,
//! stopping on the first term that cannot be divided exactly.
//! [RocqMicromega91], Positivstellensatz refutations, supplies the
//! ordered-ring certificate precedent. The kernel checks the full edit.
use super::{BigInt, Obligation, Polynomial, Proof, SourceRow, as_row, rendered};
use std::cmp::Ordering;

const QUOTIENT_STEPS: usize = 64;
const REPLAY_ATTEMPTS: usize = 4;

pub(super) fn prove(
    goal: &Obligation,
    sources: &[SourceRow],
    label: &str,
    accept: &mut impl FnMut(&[String]) -> bool,
) -> Option<Proof> {
    let target = as_row(goal, &goal.goal)?;
    if !target.equality {
        return None;
    }
    let conclusion = rendered(goal, &goal.goal)?;
    let mut steps = QUOTIENT_STEPS;
    let mut attempts = 0;
    for source in sources
        .iter()
        .filter(|source| source.row.equality && source.name != "@goal")
    {
        if steps == 0 || attempts == REPLAY_ATTEMPTS {
            break;
        }
        let Some(multiplier) = quotient(&target.poly, &source.row.poly, &mut steps) else {
            continue;
        };
        let lines = vec![format!(
            "arith {label}: {conclusion} by scale {} ({})",
            source.name,
            expression(&multiplier)
        )];
        attempts += 1;
        if accept(&lines) {
            return Some(lines);
        }
    }
    None
}

fn quotient(target: &Polynomial, divisor: &Polynomial, steps: &mut usize) -> Option<Polynomial> {
    let (divisor_monomial, divisor_coefficient) = leading(divisor)?;
    let mut remainder = target.clone();
    let mut result = Polynomial::default();
    while let Some((monomial, coefficient)) = leading(&remainder) {
        *steps = steps.checked_sub(1)?;
        let factor = remove_factors(monomial, divisor_monomial)?;
        let weight = coefficient / divisor_coefficient;
        if &weight * divisor_coefficient != *coefficient {
            return None;
        }
        let previous = monomial.to_vec();
        let mut term = Polynomial::default();
        term.add_term(factor.clone(), weight.clone())?;
        remainder.add_scaled(&divisor.multiply(&term)?, &(-1).into())?;
        if leading(&remainder)
            .is_some_and(|(next, _)| monomial_order(next, &previous) != Ordering::Less)
        {
            return None;
        }
        result.add_term(factor, weight)?;
    }
    (divisor.multiply(&result)? == *target).then_some(result)
}

// Among equal degrees, compare the sorted factor lists. Multiplication
// merges the same list into each operand and preserves the first
// difference in factor multiplicities.
fn monomial_order(a: &[String], b: &[String]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

fn leading(poly: &Polynomial) -> Option<(&[String], &BigInt)> {
    let (monomial, coefficient) = poly
        .0
        .iter()
        .max_by(|(a, _), (b, _)| monomial_order(a, b))?;
    Some((monomial, coefficient))
}

fn remove_factors(product: &[String], divisor: &[String]) -> Option<Vec<String>> {
    let mut factors = divisor.iter().peekable();
    let mut remaining = Vec::new();
    for factor in product {
        if factors.peek() == Some(&factor) {
            factors.next();
        } else {
            remaining.push(factor.clone());
        }
    }
    factors.next().is_none().then_some(remaining)
}

fn expression(poly: &Polynomial) -> String {
    if poly.0.is_empty() {
        return "0".into();
    }
    poly.0
        .iter()
        .map(|(monomial, coefficient)| {
            if monomial.is_empty() {
                return coefficient.to_string();
            }
            let factors = monomial.join(" * ");
            if *coefficient == BigInt::from(1) {
                factors
            } else {
                format!("{coefficient} * {factors}")
            }
        })
        .collect::<Vec<_>>()
        .join(" + ")
}

#[cfg(test)]
mod tests;
