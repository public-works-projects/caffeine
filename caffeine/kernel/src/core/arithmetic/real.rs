//! R-ARITH-07. Ground Real arithmetic with exact rational coefficients.
//! The carrier is an ordered field. Only coefficients are rational.
mod polynomial;
mod row;
pub(super) mod split;

use super::{
    Failure, Normalizer, Result, Rule, invalid,
    normalize::{
        EMBED, IntegerTerm, MAX_ATOM_SIZE, REAL, RingOp, embed_operand, integer_term, measure,
        visit,
    },
};
use crate::core::{Kind, Term};
use caffeine_rational::{Budget, Error, Rational};
use polynomial::Polynomial;
use row::{Relation::*, Row};
use std::cmp::Ordering;

impl From<Error> for Failure {
    fn from(error: Error) -> Self {
        match error {
            Error::Invalid => invalid("expected a rational coefficient with positive denominator"),
            Error::Limit => Self::Limit,
        }
    }
}

// Choose the domain from typed operands. A refutation has no conclusion
// operands, so consult its first premise. Each input is checked separately.
pub(super) fn applies(target: &Term, rule: &Rule<'_>) -> bool {
    let term = if matches!(target.kind(), Kind::False) {
        match rule {
            Rule::Lin(inputs) => match inputs.first() {
                Some((_, term)) => term,
                None => return false,
            },
            Rule::Round(a, _) | Rule::Product(a, _) | Rule::Scale(a, _) | Rule::Antisymm(a, _) => a,
            _ => return false,
        }
    } else {
        target
    };
    match term.as_negation().unwrap_or(term).kind() {
        Kind::Eq(a, _) => a.sort() == "Real",
        Kind::App(name, _) => name.starts_with("$real."),
        _ => false,
    }
}

pub(super) fn check(normal: &mut Normalizer<'_>, conclusion: &Term, rule: Rule<'_>) -> Result<()> {
    let goal = if matches!(conclusion.kind(), Kind::False) {
        None
    } else {
        Some(Row::read(conclusion, normal)?)
    };
    let proof = derive(normal, rule)?;
    let valid = match goal {
        None => proof.contradictory(),
        Some(target) => target.follows(&proof, normal.work.coefficients())?,
    };
    if valid {
        Ok(())
    } else {
        Err(invalid(
            "the Real arithmetic result does not establish the stated conclusion",
        ))
    }
}

// [RocqMicromega91] Micromega 9.1, Positivstellensatz refutations. Recompute
// the cone operations and track strict products only for two strict inputs.
fn derive(normal: &mut Normalizer<'_>, rule: Rule<'_>) -> Result<Row> {
    let (poly, relation) = match rule {
        Rule::Norm => return Ok(Row::zero()),
        Rule::Lin(inputs) => {
            normal.work.spend(inputs.len())?;
            let mut sum = Row::zero();
            for (weight, term) in inputs {
                let weight = Rational::parse(weight, normal.work.coefficients())?;
                let row = Row::read(term, normal)?;
                sum.accumulate(row, weight, normal.work.coefficients())?;
            }
            return Ok(sum);
        }
        Rule::Product(a, b) => {
            let a = Row::read(a, normal)?;
            let b = Row::read(b, normal)?;
            if a.relation == Equal || b.relation == Equal {
                return Err(invalid("a product needs two order comparisons"));
            }
            let tag = if a.relation == Strict && b.relation == Strict {
                Strict
            } else {
                Weak
            };
            (a.poly.product(&b.poly, normal.work.coefficients())?, tag)
        }
        Rule::Square(term) => {
            let p = normalize(term, normal, 0)?;
            (p.product(&p, normal.work.coefficients())?, Weak)
        }
        Rule::Scale(a, b) => {
            let a = Row::read(a, normal)?;
            if a.relation != Equal {
                return Err(invalid("scaling requires an equation"));
            }
            let p = normalize(b, normal, 0)?;
            (a.poly.product(&p, normal.work.coefficients())?, Equal)
        }
        Rule::Antisymm(a, b) => {
            let a = Row::read(a, normal)?;
            let b = Row::read(b, normal)?;
            if a.relation != Weak
                || b.relation != Weak
                || a.poly.compare(&b.poly, true, normal.work.coefficients())?
                    != Some(Ordering::Equal)
            {
                return Err(invalid("antisymmetry requires opposite weak bounds"));
            }
            (a.poly, Equal)
        }
        Rule::Conversion(..) | Rule::Split(..) => {
            return Err(invalid("conversion requires mixed arithmetic replay"));
        }
        Rule::Word => {
            return Err(invalid(
                "word working requires fixed-width arithmetic replay",
            ));
        }
        Rule::Round(..) | Rule::Division(..) => {
            return Err(invalid("this arithmetic rule requires integer terms"));
        }
    };
    Ok(Row { poly, relation })
}

fn normalize(term: &Term, normal: &mut Normalizer<'_>, depth: usize) -> Result<Polynomial> {
    visit(depth, normal.work)?;
    if term.sort() != REAL {
        return Err(invalid("expected a Real operand"));
    }
    let Kind::App(name, args) = term.kind() else {
        return Ok(Polynomial::atom(normal.atom_id(term, depth)?));
    };
    if name == EMBED {
        return normalize_embedding(embed_operand(args)?, normal, depth);
    }
    let Some(op) = name.strip_prefix("$real.") else {
        return Ok(Polynomial::atom(normal.atom_id(term, depth)?));
    };
    match (op, args.as_slice()) {
        ("add" | "mul", [a, b]) => {
            let operation = if op == "add" {
                RingOp::Add
            } else {
                RingOp::Mul
            };
            let a = normalize(a, normal, depth + 1)?;
            let b = normalize(b, normal, depth + 1)?;
            ring(operation, a, b, normal.work.coefficients())
        }
        ("div", [a, b]) => normalize_quotient(term, a, b, normal, depth),
        (literal, []) => Ok(Polynomial::constant(Rational::parse(
            literal,
            normal.work.coefficients(),
        )?)),
        _ => Err(invalid("invalid Real operator rank")),
    }
}

// RR-DIV. With a nonzero constant denominator, apply the exact reciprocal
// to each coefficient. A zero denominator gives zero. Otherwise retain
// the entire, checked typed quotient as an opaque atom.
fn normalize_quotient(
    term: &Term,
    numerator: &Term,
    denominator: &Term,
    normal: &mut Normalizer<'_>,
    depth: usize,
) -> Result<Polynomial> {
    if numerator.sort() != REAL {
        return Err(invalid("expected a Real numerator"));
    }
    let denominator = normalize(denominator, normal, depth + 1)?;
    if let Some(value) = denominator.constant_coefficient() {
        let numerator = normalize(numerator, normal, depth + 1)?;
        return numerator.divide(value, normal.work.coefficients());
    }
    if denominator.constant_sign() == Some(num_bigint::Sign::NoSign) {
        let mut available = MAX_ATOM_SIZE;
        measure(numerator, depth + 1, &mut available, normal.work)?;
        return Ok(Polynomial::default());
    }
    Ok(Polynomial::atom(normal.atom_id(term, depth)?))
}

// MR-NORM. [SMTLIBRealsInts27], to_real, and Mixed.int_add/int_mul.
// Expose the Int ring structure under the embedding. An embedded opaque
// leaf gets the same atom as its explicitly embedded typed Core term.
fn normalize_embedding(
    term: &Term,
    normal: &mut Normalizer<'_>,
    depth: usize,
) -> Result<Polynomial> {
    match integer_term(term, depth + 1, normal.work)? {
        IntegerTerm::Ring(operation, a, b) => {
            let a = normalize_embedding(a, normal, depth + 1)?;
            let b = normalize_embedding(b, normal, depth + 1)?;
            ring(operation, a, b, normal.work.coefficients())
        }
        IntegerTerm::Constant(value) => Ok(Polynomial::constant(Rational::fraction(
            value,
            1.into(),
            normal.work.coefficients(),
        )?)),
        IntegerTerm::FloorOfEmbed(operand) => normalize_embedding(operand, normal, depth + 2),
        IntegerTerm::Atom => {
            let embed = Term::new(REAL, Kind::App(EMBED.into(), vec![term.clone()]));
            Ok(Polynomial::atom(normal.atom_id(&embed, depth)?))
        }
    }
}

fn ring(
    operation: RingOp,
    mut a: Polynomial,
    b: Polynomial,
    work: &mut Budget,
) -> Result<Polynomial> {
    match operation {
        RingOp::Add => {
            a.sum(b, work)?;
            Ok(a)
        }
        RingOp::Mul => a.product(&b, work),
    }
}

#[cfg(test)]
mod mixed_tests;
#[cfg(test)]
mod quotient_tests;
