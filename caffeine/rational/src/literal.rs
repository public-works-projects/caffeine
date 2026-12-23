//! RR-COEFF. Parse exact signed integers, positive-denominator fractions
//! and finite decimals. The host language chooses which forms to admit.
//! [MelquiondRieuHelft2023] WhyMP §3.5. Use the E-06 fixed-width
//! base conversion for digits and decimal powers, charging every pass.
use super::{BITS, Budget, Error, Rational, Result};
use caffeine_limbs::decimal;
use num_bigint::BigInt;
use num_traits::One;

const DIGITS: usize = 1234;

impl Rational {
    pub fn parse(input: &str, work: &mut Budget) -> Result<Self> {
        if input.len() > 2 * DIGITS + 2 {
            return Err(Error::Limit);
        }
        work.spend(1 + input.len())?;
        let negative = input.starts_with('-');
        let value = input.strip_prefix('-').unwrap_or(input);
        let (n, d) = if let Some((n, d)) = value.split_once('/') {
            (integer(n, negative, work)?, integer(d, false, work)?)
        } else if let Some(whole) = value.strip_suffix(".0") {
            // Integral Real readback appends .0 even at the digit limit.
            (integer(whole, negative, work)?, BigInt::one())
        } else if let Some((whole, fraction)) = value.split_once('.') {
            if whole.is_empty() || fraction.is_empty() {
                return Err(Error::Invalid);
            }
            if whole.len() + fraction.len() > DIGITS {
                return Err(Error::Limit);
            }
            work.spend(1 + whole.len() + 2 * fraction.len())?;
            let digits = format!("{whole}{fraction}");
            let power = format!("1{}", "0".repeat(fraction.len()));
            (
                integer(&digits, negative, work)?,
                integer(&power, false, work)?,
            )
        } else {
            (integer(value, negative, work)?, BigInt::one())
        };
        Self::fraction(n, d, work)
    }
}

fn integer(text: &str, negative: bool, work: &mut Budget) -> Result<BigInt> {
    if text.len() > DIGITS {
        return Err(Error::Limit);
    }
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Error::Invalid);
    }
    // Four bits suffice per digit. Limit capacity to the published width.
    let capacity = text.len().div_ceil(8).min(BITS as usize / 32);
    work.spend((text.len() + 3) * capacity)?;
    let mut output = vec![0; capacity];
    let (negative, used) =
        decimal::parse(&mut output, text.as_bytes(), negative).ok_or(Error::Limit)?;
    super::signed::unpack(output, negative, used)
}
