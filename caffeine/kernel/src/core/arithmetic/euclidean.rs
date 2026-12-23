//! R-ARITH-06. Exact Euclidean laws for nonzero literal divisors.
//! [Boute1992], §2.4 gives the signed identity and nonnegative remainder.
//! The value rules use the signed limb evaluator proved by E-06 / Euclidean.lean.
use super::{
    Budget, Failure, Goal, Normalizer, Result, Row, budget::words, invalid, normalize::INT,
};
use crate::core::{BOOL, Kind, Term};
use crate::syntax::EuclideanLaw;
use caffeine_limbs::{canonical, euclidean};
use num_bigint::{BigInt, Sign};

pub(super) fn check(
    normal: &mut Normalizer<'_>,
    goal: &Goal,
    law: &EuclideanLaw,
    n: &Term,
    d: &Term,
) -> Result<()> {
    if n.sort() != INT {
        return Err(invalid("Euclidean division requires an integer dividend"));
    }
    let (divisor, divisor_spelling) = operand_literal(d, normal.work)?;
    if divisor.sign() == Sign::NoSign {
        return Err(invalid("Euclidean working requires a nonzero divisor"));
    }
    let quotient = || binary(INT, "$int.div", n.clone(), d.clone());
    let remainder = || binary(INT, "$int.mod", n.clone(), d.clone());
    // Normalizing the selected row checks the groundness of n, including
    // occurrences within the opaque div and mod applications.
    let expected = match law {
        EuclideanLaw::Identity => {
            let product = binary(INT, "$int.mul", quotient(), d.clone());
            Term::eq(n.clone(), binary(INT, "$int.add", product, remainder()))
        }
        EuclideanLaw::Lower => binary(BOOL, "$int.le", literal("0"), remainder()),
        EuclideanLaw::Upper => {
            let magnitude = divisor_spelling
                .strip_prefix('-')
                .unwrap_or(divisor_spelling);
            binary(BOOL, "$int.lt", remainder(), literal(magnitude))
        }
        EuclideanLaw::Quotient(q, r) | EuclideanLaw::Remainder(q, r) => {
            let (dividend, _) = operand_literal(n, normal.work)?;
            let proposed_q = number(q, normal.work)?;
            let proposed_r = number(r, normal.work)?;
            validate_pair(&dividend, &divisor, &proposed_q, &proposed_r, normal.work)?;
            if matches!(law, EuclideanLaw::Quotient(..)) {
                Term::eq(quotient(), literal(q))
            } else {
                Term::eq(remainder(), literal(r))
            }
        }
    };

    check_exact(goal, &normal.row(&expected)?, normal.work)
}

fn check_exact(goal: &Goal, proof: &Row, work: &mut Budget) -> Result<()> {
    if let Goal::Row(target) = goal
        && target.equal == proof.equal
        && (target
            .polynomial
            .agrees(&proof.polynomial, false, false, work)?
            || (proof.equal
                && target
                    .polynomial
                    .agrees(&proof.polynomial, true, false, work)?))
    {
        return Ok(());
    }
    Err(invalid(
        "the stated conclusion does not match the selected Euclidean law",
    ))
}

fn operand_literal<'t>(term: &'t Term, work: &mut Budget) -> Result<(BigInt, &'t str)> {
    if term.sort() == INT
        && let Kind::App(name, args) = term.kind()
        && args.is_empty()
        && let Some(spelling) = name.strip_prefix("$int.")
    {
        return Ok((number(spelling, work)?, spelling));
    }
    Err(invalid(
        "Euclidean working requires a canonical integer literal",
    ))
}

fn number(spelling: &str, work: &mut Budget) -> Result<BigInt> {
    let value = work.number(spelling)?;
    let digits = spelling.strip_prefix('-').unwrap_or(spelling);
    if digits.starts_with('0') && spelling != "0" {
        return Err(invalid(
            "Euclidean working requires a canonical integer literal",
        ));
    }
    Ok(value)
}

fn literal(spelling: &str) -> Term {
    Term::new(INT, Kind::App(format!("$int.{spelling}"), Vec::new()))
}

fn binary(sort: &str, name: &str, a: Term, b: Term) -> Term {
    Term::new(sort, Kind::App(name.into(), vec![a, b]))
}

fn validate_pair(n: &BigInt, d: &BigInt, q: &BigInt, r: &BigInt, work: &mut Budget) -> Result<()> {
    let buffers = words(n) + words(d) + 2;
    work.cross(n, d)?;
    work.spend(2 * buffers)?;
    let (n_sign, mut quotient) = n.to_u32_digits();
    let (d_sign, divisor) = d.to_u32_digits();
    let mut remainder = vec![0; divisor.len() + 1];
    let (negative, q_len, r_len) = euclidean::div_rem(
        &mut quotient,
        n_sign == Sign::Minus,
        &divisor,
        d_sign == Sign::Minus,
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
    let q_sign = if negative { Sign::Minus } else { Sign::Plus };
    let actual_q = BigInt::from_slice(q_sign, &quotient[..q_len]);
    let actual_r = BigInt::from_slice(Sign::Plus, &remainder[..r_len]);
    if (&actual_q, &actual_r) != (q, r) {
        return Err(invalid(
            "the proposed Euclidean quotient and remainder do not match the literal operands",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
