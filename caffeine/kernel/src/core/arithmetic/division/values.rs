use super::{Budget, Convention, INT, Kind, Result, Term, invalid};
use crate::core::arithmetic::{Failure, budget::words};
use caffeine_limbs::{canonical, euclidean};
use num_bigint::{BigInt, Sign};

pub(super) fn operand_literal<'t>(term: &'t Term, work: &mut Budget) -> Result<(BigInt, &'t str)> {
    if term.sort() == INT
        && let Kind::App(name, args) = term.kind()
        && args.is_empty()
        && let Some(spelling) = name.strip_prefix("$int.")
    {
        return Ok((number(spelling, work)?, spelling));
    }
    Err(invalid(
        "division working requires a canonical integer literal",
    ))
}

pub(super) fn number(spelling: &str, work: &mut Budget) -> Result<BigInt> {
    let value = work.number(spelling)?;
    let digits = spelling.strip_prefix('-').unwrap_or(spelling);
    if digits.starts_with('0') && spelling != "0" {
        return Err(invalid(
            "division working requires a canonical integer literal",
        ));
    }
    Ok(value)
}

pub(super) fn verify(
    convention: Convention,
    n: &Term,
    d: &Term,
    q: &str,
    r: &str,
    work: &mut Budget,
) -> Result<()> {
    let (dividend, _) = operand_literal(n, work)?;
    let (divisor, _) = operand_literal(d, work)?;
    let quotient = number(q, work)?;
    let remainder = number(r, work)?;
    validate_pair(convention, &dividend, &divisor, &quotient, &remainder, work)
}

#[derive(Clone, Copy)]
enum Transform {
    Unchanged,
    NegateDividend,
    NegateBoth,
}

impl Transform {
    fn select(convention: Convention, n: Sign, d: Sign) -> Self {
        match (convention, n, d) {
            (Convention::Trunc, Sign::Minus, _) => Self::NegateDividend,
            (Convention::Floor, _, Sign::Minus) => Self::NegateBoth,
            _ => Self::Unchanged,
        }
    }

    fn input_signs(self, n: Sign, d: Sign) -> (bool, bool) {
        match self {
            Self::Unchanged => (n == Sign::Minus, d == Sign::Minus),
            Self::NegateDividend => (false, d == Sign::Minus),
            Self::NegateBoth => (n == Sign::Plus, false),
        }
    }

    fn output_signs(self, quotient_negative: bool) -> (bool, bool) {
        match self {
            Self::Unchanged => (quotient_negative, false),
            Self::NegateDividend => (!quotient_negative, true),
            Self::NegateBoth => (quotient_negative, true),
        }
    }
}

// R-ARITH-06b / Arithmetic.Division.Convention.evaluator_pair. The sign
// transforms leave the limb magnitudes, buffer sizes and debit schedule
// unchanged. Validate the E-06 prefixes before changing the output signs.
pub(super) fn validate_pair(
    convention: Convention,
    n: &BigInt,
    d: &BigInt,
    q: &BigInt,
    r: &BigInt,
    work: &mut Budget,
) -> Result<()> {
    // R-ARITH-06c. At zero the totalized pair is exactly (0, n).
    if d.sign() == Sign::NoSign {
        work.spend(words(q) + words(r) + words(n))?;
        return if q.sign() == Sign::NoSign && r == n {
            Ok(())
        } else {
            Err(pair_mismatch())
        };
    }
    let buffers = words(n) + words(d) + 2;
    work.cross(n, d)?;
    work.spend(2 * buffers)?;
    let (n_sign, mut quotient) = n.to_u32_digits();
    let (d_sign, divisor) = d.to_u32_digits();
    let transform = Transform::select(convention, n_sign, d_sign);
    let (n_negative, d_negative) = transform.input_signs(n_sign, d_sign);
    let mut remainder = vec![0; divisor.len() + 1];
    let (negative, q_len, r_len) = euclidean::div_rem(
        &mut quotient,
        n_negative,
        &divisor,
        d_negative,
        &mut remainder,
    )
    .ok_or(Failure::Limit)?;

    work.spend(words(q) + words(r) + buffers)?;
    if q_len > quotient.len()
        || r_len > divisor.len()
        || canonical::canonical(&quotient, negative) != (negative, q_len)
        || canonical::canonical(&remainder, false) != (false, r_len)
    {
        return Err(Failure::Limit);
    }
    let (q_negative, r_negative) = transform.output_signs(negative);
    let actual_q = signed_value(q_negative, &quotient[..q_len]);
    let actual_r = signed_value(r_negative, &remainder[..r_len]);
    if (&actual_q, &actual_r) != (q, r) {
        return Err(pair_mismatch());
    }
    Ok(())
}

fn pair_mismatch() -> Failure {
    invalid(
        "the proposed quotient and remainder do not match the literal operands for this division convention",
    )
}

fn signed_value(negative: bool, digits: &[u32]) -> BigInt {
    let sign = match (digits.is_empty(), negative) {
        (true, _) => Sign::NoSign,
        (false, true) => Sign::Minus,
        (false, false) => Sign::Plus,
    };
    BigInt::from_slice(sign, digits)
}
