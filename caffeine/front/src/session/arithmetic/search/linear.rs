// Search only: eliminate columns while carrying the signed source weights.
use super::{BigInt, Polynomial, Sign, Weights};
use crate::session::arithmetic::polynomial::{Monomial, gcd};
use std::collections::{BTreeMap, BTreeSet};

pub(super) const MAX_ROWS: usize = 100;
const MAX_PAIRS: usize = 256;

#[derive(Clone)]
pub(in crate::session::arithmetic) struct Combination {
    strict: bool,
    pub(super) row: Polynomial,
    pub(in crate::session::arithmetic) weights: Weights,
}

impl Combination {
    pub(super) fn input(name: String, row: Polynomial, sign: i32) -> Self {
        Self {
            row,
            strict: false,
            weights: BTreeMap::from([(name, sign.into())]),
        }
    }

    pub(in crate::session::arithmetic) fn real(
        name: &str,
        row: Polynomial,
        weight: BigInt,
        strict: bool,
    ) -> Self {
        Self {
            row,
            strict,
            weights: BTreeMap::from([(name.into(), weight)]),
        }
    }

    fn join(&self, left: &BigInt, other: &Self, right: &BigInt) -> Option<Self> {
        let mut row = self.row.scale(left)?;
        row.add_scaled(&other.row, right)?;
        let mut weights: Weights = self
            .weights
            .iter()
            .map(|(name, w)| (name.clone(), w * left))
            .collect();
        for (name, weight) in &other.weights {
            *weights.entry(name.clone()).or_default() += weight * right;
        }
        weights.retain(|_, w| w.sign() != Sign::NoSign);
        weights.values().all(|w| w.bits() <= 384).then_some(Self {
            row,
            weights,
            strict: self.strict || other.strict,
        })
    }

    fn impossible(&self) -> bool {
        self.row.is_constant()
            && match self.row.offset().sign() {
                Sign::Minus => true,
                Sign::NoSign => self.strict,
                Sign::Plus => false,
            }
    }
}

pub(in crate::session::arithmetic) fn contradiction(input: &[Combination]) -> Option<Combination> {
    let mut rows = input.to_vec();
    let mut budget = MAX_PAIRS;
    loop {
        if let Some(contradiction) = rows.iter().find(|row| row.impossible()) {
            return Some(contradiction.clone());
        }
        let pivot = pivot(&rows)?;
        let (next, found) = eliminate(rows, &pivot, &mut budget)?;
        if let Some(found) = found {
            return Some(found);
        }
        rows = next;
    }
}

fn pivot(rows: &[Combination]) -> Option<Monomial> {
    let mut counts = BTreeMap::<&Monomial, (usize, usize)>::new();
    for row in rows {
        for (column, n) in &row.row.0 {
            if column.is_empty() {
                continue;
            }
            let sides = counts.entry(column).or_default();
            if n.sign() == Sign::Plus {
                sides.0 += 1
            } else {
                sides.1 += 1
            }
        }
    }
    counts
        .into_iter()
        .min_by_key(|(_, (plus, minus))| plus * minus)
        .map(|(key, _)| key.clone())
}

fn eliminate(
    input: Vec<Combination>,
    pivot: &Monomial,
    budget: &mut usize,
) -> Option<(Vec<Combination>, Option<Combination>)> {
    let (mut plus, mut minus, mut output) = (Vec::new(), Vec::new(), Vec::new());
    for combination in input {
        match combination.row.0.get(pivot).map(BigInt::sign) {
            Some(Sign::Plus) => plus.push(combination),
            Some(Sign::Minus) => minus.push(combination),
            _ => output.push(combination),
        }
    }
    let mut seen: BTreeSet<_> = output
        .iter()
        .map(|row| (row.row.clone(), row.strict))
        .collect();
    for positive in &plus {
        for negative in &minus {
            *budget = budget.checked_sub(1)?;
            let left = -&negative.row.0[pivot];
            let right = &positive.row.0[pivot];
            let divisor = gcd(left.clone(), right.clone());
            let Some(row) = positive.join(&(left / &divisor), negative, &(right / divisor)) else {
                continue;
            };
            if row.impossible() {
                return Some((output, Some(row)));
            }
            if !row.row.is_constant() && seen.insert((row.row.clone(), row.strict)) {
                output.push(row);
            }
            if output.len() == MAX_ROWS {
                return None;
            }
        }
    }
    Some((output, None))
}
