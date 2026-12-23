//! MR-SPLIT. [CheungGleixnerSteffy2017], VIPR, manuscript §4, Example 5
//! and Remark 6. Check the same result under adjacent integer halfspaces.
//! MixedExtras.lean proves the join with independently scoped guards.
use super::{
    Normalizer, Result, invalid,
    polynomial::Polynomial,
    row::{Relation, Row},
};
use crate::core::arithmetic::{
    Failure,
    budget::{Budget, words},
    normalize::{EMBED, INT, REAL},
};
use crate::core::{BOOL, Kind, Term};
use caffeine_rational::Rational;

const MAX_INPUTS: usize = 100;

enum Side {
    Left,
    Right,
}

struct Guard {
    atom: usize,
    bound: Rational,
    side: Side,
}

impl Guard {
    fn row(&self, work: &mut Budget) -> Result<Row> {
        work.spend(words(self.bound.numerator()) + words(self.bound.denominator()))?;
        let bound = Polynomial::constant(self.bound.clone());
        let variable = Polynomial::atom(self.atom);
        let (mut positive, negative) = match self.side {
            Side::Left => (bound, variable),
            Side::Right => (variable, bound),
        };
        positive.difference(negative, work.coefficients())?;
        Ok(Row {
            poly: positive,
            relation: Relation::Weak,
        })
    }

    fn error(&self, failure: Failure) -> Failure {
        let side = match self.side {
            Side::Left => "left",
            Side::Right => "right",
        };
        match failure {
            Failure::Invalid(message) => Failure::Invalid(format!("{side} split arm: {message}")),
            Failure::Limit => Failure::Limit,
        }
    }
}

type Arm<'a> = Vec<(&'a str, Option<&'a Term>)>;

pub(in crate::core::arithmetic) fn check(
    normal: &mut Normalizer<'_>,
    target: &Term,
    variable: &Term,
    threshold: &str,
    left: Vec<(&str, Option<&Term>)>,
    right: Vec<(&str, Option<&Term>)>,
) -> Result<()> {
    if left.len() > MAX_INPUTS || right.len() > MAX_INPUTS {
        return Err(Failure::Limit);
    }
    let previous = normal.atom_count();
    let result = check_split(normal, target, variable, threshold, left, right);
    normal.truncate_atoms(previous);
    result
}

fn check_split(
    normal: &mut Normalizer<'_>,
    target: &Term,
    variable: &Term,
    threshold: &str,
    left: Arm<'_>,
    right: Arm<'_>,
) -> Result<()> {
    if variable.sort() != INT || !matches!(variable.kind(), Kind::Local(_)) {
        return Err(invalid("split working requires an Int local variable"));
    }
    let goal = target_row(target, normal)?;
    normal.work.spend(left.len() + right.len())?;
    let k = normal.work.number(threshold)?;
    normal.work.spend(words(&k))?;
    let successor = &k + 1;
    normal.work.coefficient(&successor)?;
    let key = Term::new(REAL, Kind::App(EMBED.into(), vec![variable.clone()]));
    let atom = normal.atom_id(&key, 0)?;
    for (side, endpoint, inputs) in [(Side::Left, k, left), (Side::Right, successor, right)] {
        let bound = Rational::fraction(endpoint, 1.into(), normal.work.coefficients())?;
        let guard = Guard { atom, bound, side };
        check_arm(normal, goal.as_ref(), &guard, inputs).map_err(|failure| guard.error(failure))?;
    }
    Ok(())
}

fn target_row(target: &Term, normal: &mut Normalizer<'_>) -> Result<Option<Row>> {
    if target.sort() == BOOL && matches!(target.kind(), Kind::False) {
        return Ok(None);
    }
    let row = Row::read(target, normal)?;
    if row.relation == Relation::Equal {
        return Err(invalid(
            "split working requires a Real inequality or false conclusion",
        ));
    }
    row.poly.require_affine(normal.work.coefficients())?;
    Ok(Some(row))
}

fn check_arm(
    normal: &mut Normalizer<'_>,
    goal: Option<&Row>,
    guard: &Guard,
    inputs: Arm<'_>,
) -> Result<()> {
    let mut sum = Row::zero();
    for (weight, fact) in inputs {
        let weight = Rational::parse(weight, normal.work.coefficients())?;
        let row = match fact {
            Some(fact) => {
                let row = Row::read(fact, normal)?;
                row.poly.require_affine(normal.work.coefficients())?;
                row
            }
            None => guard.row(normal.work)?,
        };
        sum.accumulate(row, weight, normal.work.coefficients())?;
    }
    let valid = match goal {
        Some(goal) => goal.follows(&sum, normal.work.coefficients())?,
        None => sum.contradictory(),
    };
    if valid {
        Ok(())
    } else {
        Err(invalid(
            "the linear combination does not establish the stated conclusion",
        ))
    }
}

#[cfg(test)]
mod tests;
