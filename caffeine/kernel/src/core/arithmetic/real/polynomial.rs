//! R-ARITH-07 RR-NORM, RR-COEFF. Sparse polynomials with reduced rational
//! coefficients. [GregoireMahboubi2005] Grégoire and Mahboubi, Proving
//! Equalities in a Commutative Ring Done Right in Coq (2005), §3.2,
//! motivates the evaluation-preserving normalization. Here a sorted list
//! of typed atom IDs retains each factor's multiplicity.
use super::super::{Failure, Result};
use caffeine_rational::{Budget, Rational};
use num_bigint::Sign;
use std::{
    cmp::Ordering,
    collections::{BTreeMap, btree_map::Entry},
};

const MAX_MONOMIALS: usize = 512;
const MAX_DEGREE: usize = 32;

type Monomial = Vec<usize>;

#[derive(Default)]
pub(super) struct Polynomial(BTreeMap<Monomial, Rational>);

impl Polynomial {
    pub(super) fn constant(value: Rational) -> Self {
        if value.sign() == Sign::NoSign {
            Self::default()
        } else {
            Self(BTreeMap::from([(Vec::new(), value)]))
        }
    }

    pub(super) fn atom(id: usize) -> Self {
        Self(BTreeMap::from([(vec![id], Rational::one())]))
    }

    pub(super) fn sum(&mut self, other: Self, work: &mut Budget) -> Result<()> {
        self.accumulate(other, work, |coefficient, _| Ok(coefficient))
    }

    pub(super) fn difference(&mut self, other: Self, work: &mut Budget) -> Result<()> {
        self.accumulate(other, work, |coefficient, work| {
            Ok(coefficient.negate(work)?)
        })
    }

    pub(super) fn negate(&mut self, work: &mut Budget) -> Result<()> {
        let mut next = std::mem::take(self);
        for coefficient in next.0.values_mut() {
            work.spend(1)?;
            let value = std::mem::replace(coefficient, Rational::zero());
            *coefficient = value.negate(work)?;
        }
        *self = next;
        Ok(())
    }

    pub(super) fn add_scaled(
        &mut self,
        other: Self,
        weight: &Rational,
        work: &mut Budget,
    ) -> Result<()> {
        self.accumulate(other, work, |coefficient, work| {
            Ok(coefficient.mul(weight, work)?)
        })
    }

    // If an operation fails, the unpublished accumulator is discarded along
    // with the current row. Its work debit remains on the caller's budget.
    fn accumulate(
        &mut self,
        other: Self,
        work: &mut Budget,
        coefficient: impl Fn(Rational, &mut Budget) -> Result<Rational>,
    ) -> Result<()> {
        let mut next = std::mem::take(self);
        for (monomial, value) in other.0 {
            work.spend(1)?;
            let value = coefficient(value, work)?;
            next.add_term(monomial, value, work)?;
        }
        *self = next;
        Ok(())
    }

    fn add_term(&mut self, monomial: Monomial, value: Rational, work: &mut Budget) -> Result<()> {
        if value.sign() == Sign::NoSign {
            return Ok(());
        }
        // Meter map operations by key width and a logarithmic search charge.
        // The table size and every factor list have independent hard bounds.
        let entries = self.0.len();
        work.spend((1 + monomial.len()) * (1 + (entries + 1).ilog2() as usize))?;
        match self.0.entry(monomial) {
            Entry::Occupied(mut entry) => {
                let sum = entry.get().add(&value, work)?;
                if sum.sign() == Sign::NoSign {
                    entry.remove();
                } else {
                    entry.insert(sum);
                }
            }
            Entry::Vacant(entry) => {
                if entries == MAX_MONOMIALS {
                    return Err(Failure::Limit);
                }
                entry.insert(value);
            }
        }
        Ok(())
    }

    pub(super) fn product(&self, other: &Self, work: &mut Budget) -> Result<Self> {
        work.spend(1 + self.0.len() * other.0.len())?;
        if self.0.is_empty() || other.0.is_empty() {
            return Ok(Self::default());
        }
        let mut out = Self::default();
        for (left, a) in &self.0 {
            for (right, b) in &other.0 {
                let monomial = product_key(left, right, work)?;
                out.add_term(monomial, a.mul(b, work)?, work)?;
            }
        }
        Ok(out)
    }

    pub(super) fn divide(mut self, divisor: &Rational, work: &mut Budget) -> Result<Self> {
        work.spend(1)?;
        if divisor.sign() == Sign::NoSign {
            return Ok(Self::default());
        }
        for coefficient in self.0.values_mut() {
            *coefficient = coefficient.div(divisor, work)?;
        }
        Ok(self)
    }

    pub(super) fn constant_coefficient(&self) -> Option<&Rational> {
        if self.0.len() == 1 {
            self.offset()
        } else {
            None
        }
    }

    pub(super) fn constant_sign(&self) -> Option<Sign> {
        if self.0.is_empty() {
            Some(Sign::NoSign)
        } else {
            self.constant_coefficient().map(Rational::sign)
        }
    }

    pub(super) fn require_affine(&self, work: &mut Budget) -> Result<()> {
        work.spend(self.0.len())?;
        if self.0.keys().any(|key| key.len() > 1) {
            return Err(Failure::Invalid(
                "split working requires affine Real rows".into(),
            ));
        }
        Ok(())
    }

    // RR-LIN compares the constant residual only after checking the exact
    // nonconstant coefficients in the requested orientation.
    pub(super) fn compare(
        &self,
        other: &Self,
        opposite: bool,
        work: &mut Budget,
    ) -> Result<Option<Ordering>> {
        if !self.same_terms(other, opposite, work)? {
            return Ok(None);
        }
        let zero = Rational::zero();
        let left = self.offset().unwrap_or(&zero);
        let right = other.offset().unwrap_or(&zero);
        let reversed;
        let right = if opposite {
            work.spend(1 + words(right))?;
            reversed = right.clone().negate(work)?;
            &reversed
        } else {
            right
        };
        Ok(Some(left.compare(right, work)?))
    }

    fn offset(&self) -> Option<&Rational> {
        self.0
            .first_key_value()
            .filter(|(key, _)| key.is_empty())
            .map(|(_, value)| value)
    }

    fn nonconstant(&self) -> impl Iterator<Item = (&Monomial, &Rational)> {
        self.0.iter().filter(|(key, _)| !key.is_empty())
    }

    fn same_terms(&self, other: &Self, opposite: bool, work: &mut Budget) -> Result<bool> {
        let mut source = other.nonconstant();
        for (key, value) in self.nonconstant() {
            work.spend(1)?;
            let Some((source_key, source_value)) = source.next() else {
                return Ok(false);
            };
            work.spend(key.len() + source_key.len())?;
            if key != source_key || !same_coefficient(value, source_value, opposite, work)? {
                return Ok(false);
            }
        }
        work.spend(1)?;
        Ok(source.next().is_none())
    }
}

fn product_key(left: &[usize], right: &[usize], work: &mut Budget) -> Result<Monomial> {
    let length = left.len() + right.len();
    if length > MAX_DEGREE {
        return Err(Failure::Limit);
    }
    // Merging sorted factors takes at most one comparison and copy per factor.
    work.spend(1 + 2 * length)?;
    let mut key = Vec::with_capacity(length);
    let mut a = left.iter().peekable();
    let mut b = right.iter().peekable();
    while let (Some(x), Some(y)) = (a.peek(), b.peek()) {
        if x <= y {
            key.extend(a.next().copied());
        } else {
            key.extend(b.next().copied());
        }
    }
    key.extend(a.chain(b).copied());
    Ok(key)
}

fn same_coefficient(a: &Rational, b: &Rational, opposite: bool, work: &mut Budget) -> Result<bool> {
    work.spend(1 + words(a) + words(b))?;
    // Stored coefficients are canonical and nonzero, including after merging.
    Ok((a.sign() != b.sign()) == opposite
        && a.numerator().magnitude() == b.numerator().magnitude()
        && a.denominator() == b.denominator())
}

fn words(value: &Rational) -> usize {
    (value.numerator().bits().div_ceil(32) + value.denominator().bits().div_ceil(32)) as usize
}

#[cfg(test)]
mod tests;
