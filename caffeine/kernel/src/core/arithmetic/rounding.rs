//! R-ARITH-02. Signed affine cuts, refining AR-ROUND.
//! [RocqMicromega91] Rocq 9.1, Micromega, “Cutting plane proofs”.
//! For d > 0 write the constant b = d*c + r, 0 <= r < d. Every
//! variable coefficient must divide exactly. A negative rounded value
//! would make the original at most -d + r, contradicting the premise.
//!
//! [SedgewickWayne2011] Sedgewick & Wayne, Algorithms, 4e (2011), §3.1.
//! Use the sorted array only for one affine cut. Normalizer atom indices
//! are shared between premise and target. Insertions are ascending.
//! [MelquiondRieuHelft2023] Melquiond & Rieu-Helft, WhyMP (2023), §2.3.
//! Use little-endian magnitudes with the local Euclidean sign adjustment.
use super::{Budget, Failure, Goal, Polynomial, Result, Row, invalid, normalize::MAX_ATOMS};
use caffeine_limbs::{canonical, euclidean};
use caffeine_ordered::Map;
use num_bigint::{BigInt, Sign};

struct Cut {
    constant: BigInt,
    variables: Map<u16, MAX_ATOMS>,
    quotients: Vec<BigInt>,
}

pub(super) fn check(goal: &Goal, row: Row, divisor: &BigInt, work: &mut Budget) -> Result<()> {
    let first = Cut::new(&row.polynomial, divisor, work)?;
    match first.check(goal, work) {
        Err(Failure::Invalid(_)) if row.equal => {
            let mut opposite = row.polynomial;
            opposite.negate(work)?;
            Cut::new(&opposite, divisor, work)?.check(goal, work)
        }
        result => result,
    }
}

impl Cut {
    fn new(poly: &Polynomial, divisor: &BigInt, work: &mut Budget) -> Result<Self> {
        let mut cut = Self {
            constant: BigInt::ZERO,
            variables: Map::new(0),
            quotients: Vec::new(),
        };
        for (term, value) in poly.terms() {
            // Preserve the previous cost order, including rejected terms
            // and the insertion charge for a constant rounded to zero.
            work.cross(value, divisor)?;
            match term {
                [] => {
                    cut.constant = divide(value, divisor, false)?;
                    work.spend(1)?;
                }
                &[id] => {
                    let quotient = divide(value, divisor, true)?;
                    work.spend(2)?;
                    cut.append(id, quotient)?;
                }
                _ => return Err(invalid("rounding requires an affine row")),
            }
        }
        Ok(cut)
    }

    fn append(&mut self, id: usize, quotient: BigInt) -> Result<()> {
        let key = u32::try_from(id).map_err(|_| Failure::Limit)?;
        let index = u16::try_from(self.quotients.len()).map_err(|_| Failure::Limit)?;
        if id >= MAX_ATOMS
            || quotient.sign() == Sign::NoSign
            || self
                .variables
                .as_slice()
                .last()
                .is_some_and(|&(last, _)| last >= key)
            || !self.variables.insert(key, index)
        {
            return Err(Failure::Limit);
        }
        self.quotients.push(quotient);
        Ok(())
    }

    fn check(&self, goal: &Goal, work: &mut Budget) -> Result<()> {
        let valid = match goal {
            Goal::False => self.variables.is_empty() && self.constant.sign() == Sign::Minus,
            Goal::Row(target) => !target.equal && self.entails(&target.polynomial, work)?,
        };
        if valid {
            Ok(())
        } else {
            Err(invalid(
                "arithmetic result does not entail the stated conclusion",
            ))
        }
    }

    fn entails(&self, target: &Polynomial, work: &mut Budget) -> Result<bool> {
        let mut variables = self.variables.as_slice().iter();
        let mut constant = &BigInt::ZERO;
        for (term, value) in target.terms() {
            if term.is_empty() {
                constant = value;
                continue;
            }
            let Some(&(key, index)) = variables.next() else {
                return Ok(false);
            };
            let coefficient = self
                .quotients
                .get(usize::from(index))
                .ok_or(Failure::Limit)?;
            work.spend(term.len() + 2)?;
            work.combine(value, coefficient)?;
            if term != [key as usize] || value != coefficient {
                return Ok(false);
            }
        }
        if variables.next().is_some() {
            return Ok(false);
        }
        work.combine(constant, &self.constant)?;
        Ok(constant >= &self.constant)
    }
}

fn divide(value: &BigInt, divisor: &BigInt, exact: bool) -> Result<BigInt> {
    let (sign, mut q) = value.to_u32_digits();
    let (positive, d) = divisor.to_u32_digits();
    if positive != Sign::Plus {
        return Err(invalid("rounding divisor must be positive"));
    }
    let mut r = vec![0; d.len().checked_add(1).ok_or(Failure::Limit)?];
    let (negative, n, m) =
        euclidean::div_rem(&mut q, sign == Sign::Minus, &d, false, &mut r).ok_or(Failure::Limit)?;
    if canonical::canonical(&q, negative) != (negative, n) || canonical::canonical(&r, false).1 != m
    {
        return Err(Failure::Limit);
    }
    if exact && m != 0 {
        return Err(invalid(
            "rounding divisor must divide each variable coefficient",
        ));
    }
    let sign = if negative { Sign::Minus } else { Sign::Plus };
    Ok(BigInt::from_slice(sign, &q[..n]))
}

#[cfg(test)]
fn reference(goal: &Goal, row: Row, divisor: &BigInt, work: &mut Budget) -> Result<()> {
    let first = Row::lower(row.polynomial.rounded(divisor, work)?);
    match goal.check(&first, work) {
        Err(Failure::Invalid(_)) if row.equal => {
            let mut opposite = row.polynomial;
            opposite.negate(work)?;
            let second = Row::lower(opposite.rounded(divisor, work)?);
            goal.check(&second, work)
        }
        result => result,
    }
}

#[cfg(test)]
mod tests;
