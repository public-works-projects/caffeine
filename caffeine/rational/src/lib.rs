//! RR-COEFF. Exact rational coefficients for ordered-ring certificates.
//! Every returned pair is reduced and has a positive denominator. Work
//! exhaustion is distinct from an ill-formed input, with no partial value.
#![forbid(unsafe_code)]

mod literal;
mod reduce;
mod signed;
use signed::product;

use num_bigint::{BigInt, Sign};
use num_traits::{One, Zero};
use std::{cmp::Ordering, fmt};

const BITS: u64 = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Invalid,
    Limit,
}

type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Clone)]
pub struct Budget(usize);

impl Budget {
    pub fn new(units: usize) -> Self {
        Self(units)
    }

    pub fn remaining(&self) -> usize {
        self.0
    }

    pub fn spend(&mut self, units: usize) -> Result<()> {
        if units > self.0 {
            self.0 = 0;
            return Err(Error::Limit);
        }
        self.0 -= units;
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rational {
    n: BigInt,
    d: BigInt,
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.n, self.d)
    }
}

impl Rational {
    pub fn zero() -> Self {
        Self {
            n: BigInt::ZERO,
            d: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            n: BigInt::one(),
            d: BigInt::one(),
        }
    }

    pub fn numerator(&self) -> &BigInt {
        &self.n
    }
    pub fn denominator(&self) -> &BigInt {
        &self.d
    }
    pub fn sign(&self) -> Sign {
        self.n.sign()
    }

    pub fn fraction(n: BigInt, d: BigInt, work: &mut Budget) -> Result<Self> {
        work.spend(1)?;
        if d.sign() != Sign::Plus {
            return Err(Error::Invalid);
        }
        if n.bits() > BITS || d.bits() > BITS {
            return Err(Error::Limit);
        }
        Self::reduce(n, d, work)
    }

    pub fn negate(mut self, work: &mut Budget) -> Result<Self> {
        work.spend(1)?;
        self.n = -self.n;
        Ok(self)
    }

    // RR-COEFF. Each input field has at most BITS bits. Each product
    // has at most 2*BITS and the sum at most 2*BITS+1. Reduce only once.
    pub fn add(&self, other: &Self, work: &mut Budget) -> Result<Self> {
        let (left, right) = self.cross(other, work)?;
        let n = signed::sum(&left, &right, work)?;
        let d = product(&self.d, &other.d, work)?;
        Self::reduce(n, d, work)
    }

    pub fn mul(&self, other: &Self, work: &mut Budget) -> Result<Self> {
        let n = product(&self.n, &other.n, work)?;
        let d = product(&self.d, &other.d, work)?;
        Self::reduce(n, d, work)
    }

    // RR-DIV. Use the fixed zero completion. Otherwise cross-multiply
    // within the same scratch width as multiplication and reduce once.
    pub fn div(&self, other: &Self, work: &mut Budget) -> Result<Self> {
        work.spend(1)?;
        if other.sign() == Sign::NoSign {
            return Ok(Self::zero());
        }
        let n = product(&self.n, &other.d, work)?;
        let d = product(&self.d, &other.n, work)?;
        if d.sign() == Sign::Minus {
            Self::reduce(-n, -d, work)
        } else {
            Self::reduce(n, d, work)
        }
    }

    // Both denominators are positive. Compare scratch values directly
    // so a residual can be tested even when it would exceed BITS.
    pub fn compare(&self, other: &Self, work: &mut Budget) -> Result<Ordering> {
        let (left, right) = self.cross(other, work)?;
        signed::compare(&left, &right, work)
    }

    fn cross(&self, other: &Self, work: &mut Budget) -> Result<(BigInt, BigInt)> {
        let left = product(&self.n, &other.d, work)?;
        let right = product(&other.n, &self.d, work)?;
        Ok((left, right))
    }

    fn reduce(n: BigInt, d: BigInt, work: &mut Budget) -> Result<Self> {
        work.spend(1)?;
        if n.bits() > 2 * BITS + 1 || d.bits() > 2 * BITS {
            return Err(Error::Limit);
        }
        if d.sign() != Sign::Plus {
            return Err(Error::Invalid);
        }
        if n.is_zero() {
            return Ok(Self::zero());
        }
        let (n, d) = reduce::cancel(n, d, work)?;
        if n.bits() > BITS || d.bits() > BITS {
            return Err(Error::Limit);
        }
        if d.sign() != Sign::Plus {
            return Err(Error::Invalid);
        }
        Ok(Self { n, d })
    }
}

fn words(value: &BigInt) -> usize {
    value.bits().div_ceil(32) as usize
}
