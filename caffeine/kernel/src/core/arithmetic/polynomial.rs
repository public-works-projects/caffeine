use super::budget::{Budget, words};
#[cfg(test)]
use super::invalid;
use super::{Failure, Result};
use num_bigint::{BigInt, Sign};
#[cfg(test)]
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, btree_map::Entry};

const MAX_MONOMIALS: usize = 512;
const MAX_DEGREE: usize = 32;

#[derive(Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Polynomial(BTreeMap<Vec<usize>, BigInt>);

impl Polynomial {
    pub(super) fn key_units(&self, work: &mut Budget) -> Result<usize> {
        work.spend(self.0.len())?;
        Ok(self
            .0
            .iter()
            .map(|(monomial, coefficient)| 1 + monomial.len() + words(coefficient))
            .sum())
    }

    pub(super) fn constant(number: BigInt) -> Self {
        if number.is_zero() {
            Self::default()
        } else {
            Self(BTreeMap::from([(Vec::new(), number)]))
        }
    }

    pub(super) fn atom(id: usize) -> Self {
        Self(BTreeMap::from([(vec![id], BigInt::from(1))]))
    }

    pub(super) fn add_term(
        &mut self,
        monomial: Vec<usize>,
        coefficient: BigInt,
        work: &mut Budget,
    ) -> Result<()> {
        let full = self.0.len() >= MAX_MONOMIALS;
        work.spend(monomial.len() + 1)?;
        if coefficient.is_zero() {
            return Ok(());
        }
        match self.0.entry(monomial) {
            Entry::Occupied(mut entry) => {
                work.combine(entry.get(), &coefficient)?;
                *entry.get_mut() += coefficient;
                work.coefficient(entry.get())?;
                if entry.get().is_zero() {
                    entry.remove();
                }
            }
            Entry::Vacant(entry) => {
                if full {
                    return Err(Failure::Limit);
                }
                entry.insert(coefficient);
            }
        }
        Ok(())
    }

    pub(super) fn sum(&mut self, other: Self, work: &mut Budget) -> Result<()> {
        for (monomial, coefficient) in other.0 {
            self.add_term(monomial, coefficient, work)?;
        }
        Ok(())
    }

    pub(super) fn difference(&mut self, mut other: Self, work: &mut Budget) -> Result<()> {
        other.negate(work)?;
        self.sum(other, work)
    }

    pub(super) fn add_scaled(
        &mut self,
        other: Self,
        weight: &BigInt,
        work: &mut Budget,
    ) -> Result<()> {
        for (monomial, coefficient) in other.0 {
            self.add_term(monomial, work.multiply(&coefficient, weight)?, work)?;
        }
        Ok(())
    }

    pub(super) fn negate(&mut self, work: &mut Budget) -> Result<()> {
        for coefficient in self.0.values_mut() {
            work.spend(1)?;
            *coefficient = -std::mem::take(coefficient);
        }
        Ok(())
    }

    pub(super) fn product(&self, other: &Self, work: &mut Budget) -> Result<Self> {
        work.spend(self.0.len() * other.0.len())?;
        let mut out = Self::default();
        for (p, a) in &self.0 {
            for (q, b) in &other.0 {
                if p.len() + q.len() > MAX_DEGREE {
                    return Err(Failure::Limit);
                }
                let mut monomial = p.clone();
                monomial.extend(q);
                monomial.sort_unstable();
                out.add_term(monomial, work.multiply(a, b)?, work)?;
            }
        }
        Ok(out)
    }

    pub(super) fn terms(&self) -> impl Iterator<Item = (&[usize], &BigInt)> {
        self.0.iter().map(|(m, c)| (m.as_slice(), c))
    }

    #[cfg(test)]
    pub(super) fn rounded(&self, divisor: &BigInt, work: &mut Budget) -> Result<Self> {
        let mut out = Self::default();
        for (monomial, coefficient) in &self.0 {
            work.cross(coefficient, divisor)?;
            let quotient = match monomial.len() {
                0 => coefficient.div_floor(divisor),
                1 => {
                    let (quotient, rem) = coefficient.div_rem(divisor);
                    if !rem.is_zero() {
                        return Err(invalid(
                            "rounding divisor must divide each variable coefficient",
                        ));
                    }
                    quotient
                }
                _ => return Err(invalid("rounding requires an affine row")),
            };
            out.add_term(monomial.clone(), quotient, work)?;
        }
        Ok(out)
    }

    // Compare nonconstant coefficients against either orientation. The only
    // permitted weakening of a lower bound is a nonnegative constant residual.
    pub(super) fn agrees(
        &self,
        premise: &Self,
        reverse: bool,
        weaken: bool,
        work: &mut Budget,
    ) -> Result<bool> {
        if !self.same_nonconstant_terms(premise, reverse, work)? {
            return Ok(false);
        }
        let zero = BigInt::ZERO;
        let left = self.0.get(&[][..]).unwrap_or(&zero);
        let right = premise.0.get(&[][..]).unwrap_or(&zero);
        work.combine(left, right)?;
        let right = if reverse { -right } else { right.clone() };
        Ok(if weaken {
            left >= &right
        } else {
            left == &right
        })
    }

    fn same_nonconstant_terms(
        &self,
        premise: &Self,
        reverse: bool,
        work: &mut Budget,
    ) -> Result<bool> {
        let terms = self.0.iter().filter(|(m, _)| !m.is_empty());
        let mut source = premise.0.iter().filter(|(m, _)| !m.is_empty());
        for (monomial, coefficient) in terms {
            let Some((other_monomial, other_coefficient)) = source.next() else {
                return Ok(false);
            };
            work.spend(monomial.len() + other_monomial.len() + 1)?;
            work.combine(coefficient, other_coefficient)?;
            if monomial != other_monomial {
                return Ok(false);
            }
            let agrees = if reverse {
                *coefficient == -other_coefficient
            } else {
                coefficient == other_coefficient
            };
            if !agrees {
                return Ok(false);
            }
        }
        Ok(source.next().is_none())
    }

    pub(super) fn constant_sign(&self) -> Option<Sign> {
        match (self.0.len(), self.0.first_key_value()) {
            (0, _) => Some(Sign::NoSign),
            (1, Some((monomial, coefficient))) if monomial.is_empty() => Some(coefficient.sign()),
            _ => None,
        }
    }
}
