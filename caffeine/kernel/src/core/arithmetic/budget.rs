use super::{Failure, Result, invalid};
use num_bigint::BigInt;

const WORK: usize = 1_000_000;
const COEFFICIENT_BITS: u64 = 4096;
const DECIMAL_DIGITS: usize = 1234;

#[derive(Clone)]
pub(super) struct Budget {
    units: caffeine_rational::Budget,
}

impl Default for Budget {
    fn default() -> Self {
        Self::new()
    }
}

impl Budget {
    #[cfg(test)]
    pub(super) fn limited(left: usize) -> Self {
        Self {
            units: caffeine_rational::Budget::new(left),
        }
    }

    #[cfg(test)]
    pub(super) fn remaining(&self) -> usize {
        self.units.remaining()
    }

    pub(super) fn new() -> Self {
        Self {
            units: caffeine_rational::Budget::new(WORK),
        }
    }

    pub(super) fn spend(&mut self, count: usize) -> Result<()> {
        self.units.spend(count).map_err(Failure::from)
    }

    pub(super) fn coefficients(&mut self) -> &mut caffeine_rational::Budget {
        &mut self.units
    }

    pub(super) fn number(&mut self, spelling: &str) -> Result<BigInt> {
        let digits = spelling.strip_prefix('-').unwrap_or(spelling);
        if digits.len() > DECIMAL_DIGITS {
            return Err(Failure::Limit);
        }
        self.spend(digits.len() + 1)?;
        if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(invalid("expected a decimal integer certificate parameter"));
        }
        let number = BigInt::parse_bytes(spelling.as_bytes(), 10)
            .ok_or_else(|| invalid("expected a decimal integer"))?;
        self.coefficient(&number)?;
        Ok(number)
    }

    pub(super) fn coefficient(&self, number: &BigInt) -> Result<()> {
        if number.bits() > COEFFICIENT_BITS {
            Err(Failure::Limit)
        } else {
            Ok(())
        }
    }

    pub(super) fn combine(&mut self, a: &BigInt, b: &BigInt) -> Result<()> {
        self.spend(words(a).max(words(b)))
    }

    pub(super) fn multiply(&mut self, a: &BigInt, b: &BigInt) -> Result<BigInt> {
        self.cross(a, b)?;
        let product = a * b;
        self.coefficient(&product)?;
        Ok(product)
    }

    pub(super) fn cross(&mut self, a: &BigInt, b: &BigInt) -> Result<()> {
        self.spend(words(a) * words(b))
    }
}

pub(super) fn words(number: &BigInt) -> usize {
    1 + number.bits() as usize / 32
}
