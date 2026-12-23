//! R-ARITH-06/06b/06c. Exact laws with the owner's fixed zero completion.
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

fn nonzero<'a>(d: &'a Term, premise: Option<&Term>, work: &mut Budget) -> Result<Nonzero<'a>> {
    if let Some(premise) = premise {
        return Ok(Nonzero::Guarded(guard::check(premise, d, work)?));
    }
    let (value, spelling) = values::operand_literal(d, work)?;
    if value.sign() == Sign::NoSign {
        return Err(invalid("division bounds require a nonzero divisor"));
    }
    Ok(Nonzero::Literal(value, spelling))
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
    if d.sort() != INT {
        return Err(invalid("division requires an integer divisor"));
    }
    // Row normalization checks groundness even inside the opaque quotient
    // and remainder applications.
    let expected = conclusion(convention, law, n, d, premise, normal.work)?;
    check_exact(goal, &normal.row(&expected)?, normal.work)
}

fn conclusion(
    convention: Convention,
    law: &DivisionLaw,
    n: &Term,
    d: &Term,
    premise: Option<&Term>,
    work: &mut Budget,
) -> Result<Term> {
    let quotient = || binary(INT, convention.quotient(), n.clone(), d.clone());
    let remainder = || binary(INT, convention.remainder(), n.clone(), d.clone());
    Ok(match law {
        DivisionLaw::Identity => {
            if let Some(premise) = premise {
                guard::identity(premise, d, work)?;
            }
            let product = binary(INT, "$int.mul", quotient(), d.clone());
            Term::eq(n.clone(), binary(INT, "$int.add", product, remainder()))
        }
        DivisionLaw::Lower | DivisionLaw::Upper => {
            let divisor = nonzero(d, premise, work)?;
            let bound = if matches!(law, DivisionLaw::Lower) {
                Bound::Lower
            } else {
                Bound::Upper
            };
            remainder_bound(convention, bound, &divisor, d, remainder())?
        }
        DivisionLaw::ZeroQuotient | DivisionLaw::ZeroRemainder => {
            guard::require_zero(premise, d, work)?;
            if matches!(law, DivisionLaw::ZeroQuotient) {
                Term::eq(quotient(), literal("0"))
            } else {
                Term::eq(remainder(), n.clone())
            }
        }
        DivisionLaw::Quotient(q, r) | DivisionLaw::Remainder(q, r) => {
            if premise.is_some() {
                return Err(invalid(
                    "division value laws require literal operands without a guard",
                ));
            }
            values::verify(convention, n, d, q, r, work)?;
            if matches!(law, DivisionLaw::Quotient(..)) {
                Term::eq(quotient(), literal(q))
            } else {
                Term::eq(remainder(), literal(r))
            }
        }
    })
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
