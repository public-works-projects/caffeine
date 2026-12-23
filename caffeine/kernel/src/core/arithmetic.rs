//! Arithmetic replay for Int, Real and fixed-width words.
mod budget;
mod division;
mod lookup;
mod mixed;
pub(crate) use mixed::Conversion;
mod normalize;
mod polynomial;
mod real;
mod relation;
mod rounding;
#[cfg(test)]
mod tests;
mod word;

use super::Term;
use crate::syntax::{DivisionLaw, division::Convention};
use budget::Budget;
use normalize::Normalizer;
use polynomial::Polynomial;
use relation::{Goal, Row};

pub(crate) use lookup::Lookup;

#[derive(Clone, Default)]
pub(crate) struct Checker {
    work: Budget,
}

pub(crate) type Arm<'a> = Vec<(&'a str, Option<&'a Term>)>;

pub(crate) enum Rule<'a> {
    Split(&'a Term, &'a str, Arm<'a>, Arm<'a>),
    Norm,
    Word,
    Conversion(Conversion<'a>),
    Division(
        Convention,
        &'a DivisionLaw,
        &'a Term,
        &'a Term,
        Option<&'a Term>,
    ),
    Lin(Vec<(&'a str, &'a Term)>),
    Round(&'a Term, &'a str),
    Product(&'a Term, &'a Term),
    Square(&'a Term),
    Scale(&'a Term, &'a Term),
    Antisymm(&'a Term, &'a Term),
}

#[derive(Debug)]
pub(crate) enum Failure {
    Invalid(String),
    Limit,
}

type Result<T> = std::result::Result<T, Failure>;

fn invalid(message: &str) -> Failure {
    Failure::Invalid(message.into())
}

impl Checker {
    pub(crate) fn check(&mut self, conclusion: &Term, rule: Rule<'_>) -> Result<()> {
        // The replay caller supplies only facts already checked in this scope.
        if let Rule::Word = rule {
            return word::check(&mut self.work, conclusion);
        }
        let mut normal = Normalizer::new(&mut self.work);
        if let Rule::Conversion(step) = rule {
            return mixed::check(normal.work, conclusion, step);
        }
        if let Rule::Split(n, k, left, right) = rule {
            return real::split::check(&mut normal, conclusion, n, k, left, right);
        }
        if real::applies(conclusion, &rule) {
            return real::check(&mut normal, conclusion, rule);
        }
        let goal = normal.goal(conclusion)?;
        match rule {
            Rule::Conversion(_) | Rule::Split(..) | Rule::Word => {
                Err(invalid("expected an integer rule"))
            }
            Rule::Division(convention, law, n, d, premise) => {
                division::check(&mut normal, &goal, convention, law, n, d, premise)
            }
            Rule::Norm => goal.check(&Row::zero(), normal.work),
            Rule::Lin(rows) => linear(&mut normal, &goal, rows),
            Rule::Round(fact, divisor) => round(&mut normal, &goal, fact, divisor),
            Rule::Product(a, b) => {
                let a = normal.row(a)?.nonnegative()?;
                let b = normal.row(b)?.nonnegative()?;
                goal.check(&Row::lower(a.product(&b, normal.work)?), normal.work)
            }
            Rule::Square(factor) => {
                let factor = normal.integer(factor, 0)?;
                goal.check(
                    &Row::lower(factor.product(&factor, normal.work)?),
                    normal.work,
                )
            }
            Rule::Scale(fact, multiplier) => {
                let a = normal.row(fact)?.equality()?;
                let b = normal.integer(multiplier, 0)?;
                goal.check(&Row::equal(a.product(&b, normal.work)?), normal.work)
            }
            Rule::Antisymm(a, b) => {
                let a = normal.row(a)?.nonnegative()?;
                let b = normal.row(b)?.nonnegative()?;
                if !a.agrees(&b, true, false, normal.work)? {
                    return Err(invalid("antisymmetry requires opposite bounds"));
                }
                goal.check(&Row::equal(a), normal.work)
            }
        }
    }
}

// R-ARITH-01 / AR-LIN adapts the certifying Farkas direction from
// [BrockschmidtEtAl2017], Brockschmidt et al., CADE 2017, §5.1 to
// polynomial rows with signed equality weights and weakening. The sum of
// nonnegative weighted bounds is nonnegative, and weighted equalities add zero.
fn linear(normal: &mut Normalizer<'_>, goal: &Goal, rows: Vec<(&str, &Term)>) -> Result<()> {
    normal.work.spend(rows.len())?;
    let mut sum = Polynomial::default();
    let mut equal = true;
    for (index, (weight, fact)) in rows.into_iter().enumerate() {
        let weight = normal.work.number(weight)?;
        let row = normal.row(fact)?;
        if !row.equal {
            if weight.sign() == num_bigint::Sign::Minus {
                return Err(Failure::Invalid(format!(
                    "the weight on input {} is negative. An inequality needs a nonnegative weight.",
                    index + 1
                )));
            }
            equal &= weight.sign() == num_bigint::Sign::NoSign;
        }
        sum.add_scaled(row.polynomial, &weight, normal.work)?;
    }
    let proof = Row {
        polynomial: sum,
        equal,
    };
    goal.check(&proof, normal.work).map_err(|error| match error {
        Failure::Invalid(_) if matches!(goal, Goal::False) => {
            if proof.polynomial.constant_sign().is_none() {
                invalid("the weighted sum still contains variable terms. Check the weights and premises to derive a contradiction.")
            } else {
                invalid("the weighted sum is consistent. Check the weights and premises to derive a contradiction.")
            }
        }
        Failure::Invalid(_) => invalid("the weighted sum does not establish the stated conclusion. Check the weights, premises and result."),
        Failure::Limit => Failure::Limit,
    })
}

// R-ARITH-01 / AR-ROUND. An integer at least c/d is at least ceil(c/d)
// for d > 0. The row's stored constant has the opposite sign to c.
fn round(normal: &mut Normalizer<'_>, goal: &Goal, fact: &Term, divisor: &str) -> Result<()> {
    let divisor = normal.work.number(divisor)?;
    if divisor.sign() != num_bigint::Sign::Plus {
        return Err(invalid("rounding divisor must be positive"));
    }
    let row = normal.row(fact)?;
    rounding::check(goal, row, &divisor, normal.work)
}
