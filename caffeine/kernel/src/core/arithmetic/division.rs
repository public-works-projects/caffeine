//! R-ARITH-06 and R-ARITH-06b. Exact laws for nonzero divisors.
//! [Boute1992], §§2.1, 2.3 and 2.4 distinguish the three remainder
//! intervals. [SMTLIBInts27] gives the semantics of the Euclidean pair.
use super::{Budget, Goal, Normalizer, Result, Row, invalid, normalize::INT};
use crate::core::{BOOL, Kind, Term};
use crate::syntax::{DivisionLaw, division::Convention};
use num_bigint::{BigInt, Sign};

mod guard;
mod values;

enum Nonzero<'a> {
    Literal(BigInt, &'a str),
    Guarded(guard::Sign),
}

impl Nonzero<'_> {
    fn magnitude(&self, divisor: &Term) -> Result<Term> {
        match self {
            Self::Literal(_, spelling) => {
                Ok(literal(spelling.strip_prefix('-').unwrap_or(spelling)))
            }
            Self::Guarded(guard::Sign::Positive) => Ok(divisor.clone()),
            Self::Guarded(guard::Sign::Negative) => {
                Ok(binary(INT, "$int.mul", literal("-1"), divisor.clone()))
            }
            Self::Guarded(guard::Sign::Nonzero) => Err(invalid(
                "the Euclidean upper bound requires a strict sign guard",
            )),
        }
    }

    fn floor_negative(&self) -> Result<bool> {
        match self {
            Self::Literal(value, _) => Ok(value.sign() == Sign::Minus),
            Self::Guarded(guard::Sign::Positive) => Ok(false),
            Self::Guarded(guard::Sign::Negative) => Ok(true),
            Self::Guarded(guard::Sign::Nonzero) => Err(invalid(
                "floor division bounds require a strict sign guard for the divisor",
            )),
        }
    }
}

pub(super) fn check(
    normal: &mut Normalizer<'_>,
    goal: &Goal,
    convention: Convention,
    law: &DivisionLaw,
    n: &Term,
    d: &Term,
    premise: Option<&Term>,
) -> Result<()> {
    if n.sort() != INT {
        return Err(invalid("division requires an integer dividend"));
    }
    let divisor = if let Some(premise) = premise {
        Nonzero::Guarded(guard::check(premise, d, normal.work)?)
    } else {
        let (value, spelling) = values::operand_literal(d, normal.work)?;
        if value.sign() == Sign::NoSign {
            return Err(invalid("division working requires a nonzero divisor"));
        }
        Nonzero::Literal(value, spelling)
    };
    let quotient = || binary(INT, convention.quotient(), n.clone(), d.clone());
    let remainder = || binary(INT, convention.remainder(), n.clone(), d.clone());
    // Row normalization checks groundness even inside the opaque quotient
    // and remainder applications.
    let expected = match law {
        DivisionLaw::Identity => {
            let product = binary(INT, "$int.mul", quotient(), d.clone());
            Term::eq(n.clone(), binary(INT, "$int.add", product, remainder()))
        }
        DivisionLaw::Lower => remainder_bound(convention, Bound::Lower, &divisor, d, remainder())?,
        DivisionLaw::Upper => remainder_bound(convention, Bound::Upper, &divisor, d, remainder())?,
        DivisionLaw::Quotient(q, r) | DivisionLaw::Remainder(q, r) => {
            let Nonzero::Literal(divisor, _) = divisor else {
                return Err(invalid(
                    "division value laws require literal operands without a guard",
                ));
            };
            let (dividend, _) = values::operand_literal(n, normal.work)?;
            let proposed_q = values::number(q, normal.work)?;
            let proposed_r = values::number(r, normal.work)?;
            values::validate_pair(
                convention,
                &dividend,
                &divisor,
                &proposed_q,
                &proposed_r,
                normal.work,
            )?;
            if matches!(law, DivisionLaw::Quotient(..)) {
                Term::eq(quotient(), literal(q))
            } else {
                Term::eq(remainder(), literal(r))
            }
        }
    };

    check_exact(goal, &normal.row(&expected)?, normal.work)
}

enum Bound {
    Lower,
    Upper,
}

fn remainder_bound(
    convention: Convention,
    bound: Bound,
    divisor: &Nonzero<'_>,
    d: &Term,
    remainder: Term,
) -> Result<Term> {
    match (convention, bound) {
        (Convention::Euclid, Bound::Lower) => Ok(binary(BOOL, "$int.le", literal("0"), remainder)),
        (Convention::Euclid, Bound::Upper) => {
            Ok(binary(BOOL, "$int.lt", remainder, divisor.magnitude(d)?))
        }
        (Convention::Floor, bound) => {
            let negative = divisor.floor_negative()?;
            let statement = match (bound, negative) {
                (Bound::Lower, false) => binary(BOOL, "$int.le", literal("0"), remainder),
                (Bound::Upper, false) => binary(BOOL, "$int.lt", remainder, d.clone()),
                (Bound::Lower, true) => binary(BOOL, "$int.lt", d.clone(), remainder),
                (Bound::Upper, true) => binary(BOOL, "$int.le", remainder, literal("0")),
            };
            Ok(statement)
        }
        (Convention::Trunc, _) => Err(invalid(
            "truncating division bounds require a dividend sign and are not supported",
        )),
    }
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
        "the stated conclusion does not match the selected division law",
    ))
}

fn literal(spelling: &str) -> Term {
    Term::new(INT, Kind::App(format!("$int.{spelling}"), Vec::new()))
}

fn binary(sort: &str, name: &str, a: Term, b: Term) -> Term {
    Term::new(sort, Kind::App(name.into(), vec![a, b]))
}

#[cfg(test)]
mod tests;
