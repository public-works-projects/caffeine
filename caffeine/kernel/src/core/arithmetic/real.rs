//! R-ARITH-07. Ground Real arithmetic with exact rational coefficients.
//! The carrier is an ordered field. Only coefficients are rational.
mod polynomial;
mod row;

use super::{Failure, Normalizer, Result, Rule, invalid, normalize::visit};
use crate::core::{Kind, Term};
use caffeine_rational::{Error, Rational};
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
        Rule::Round(..) | Rule::Division(..) => {
            return Err(invalid("this arithmetic rule requires integer terms"));
        }
    };
    Ok(Row { poly, relation })
}

fn normalize(term: &Term, normal: &mut Normalizer<'_>, depth: usize) -> Result<Polynomial> {
    visit(depth, normal.work)?;
    if term.sort() != "Real" {
        return Err(invalid("expected a Real operand"));
    }
    if let Kind::App(name, args) = term.kind()
        && let Some(op) = name.strip_prefix("$real.")
    {
        match (op, args.as_slice()) {
            ("add" | "mul", [a, b]) => {
                let mut a = normalize(a, normal, depth + 1)?;
                let b = normalize(b, normal, depth + 1)?;
                if op == "mul" {
                    return a.product(&b, normal.work.coefficients());
                }
                a.sum(b, normal.work.coefficients())?;
                return Ok(a);
            }
            (literal, []) => {
                return Ok(Polynomial::constant(Rational::parse(
                    literal,
                    normal.work.coefficients(),
                )?));
            }
            _ => return Err(invalid("invalid Real operator rank")),
        }
    }
    Ok(Polynomial::atom(normal.atom_id(term, depth)?))
}
