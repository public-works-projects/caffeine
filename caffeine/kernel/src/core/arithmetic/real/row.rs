//! R-ARITH-07 RR-REL, RR-LIN. See Arithmetic.RealRules.
//! [AletheSpec], Alethe specification, Rule 11 la_generic, steps 1–5.
//! Use order complements without an integer unit shift.
use super::{Normalizer, Result, invalid, polynomial::Polynomial};
use crate::core::{BOOL, Kind, Term};
use caffeine_rational::{Budget, Rational};
use num_bigint::Sign;
use std::cmp::Ordering;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Relation {
    Equal,
    Weak,
    Strict,
}

use Relation::*;

pub(super) struct Row {
    pub(super) poly: Polynomial,
    pub(super) relation: Relation,
}

impl Row {
    pub(super) fn zero() -> Self {
        Self {
            poly: Polynomial::default(),
            relation: Equal,
        }
    }

    pub(super) fn read(term: &Term, normal: &mut Normalizer<'_>) -> Result<Self> {
        normal.work.spend(1)?;
        if term.sort() != BOOL {
            return Err(invalid("arithmetic relation must be Boolean"));
        }
        let negated = term.as_negation();
        let (a, b, relation) = match negated.unwrap_or(term).kind() {
            Kind::Eq(a, b) if negated.is_none() => (a, b, Equal),
            Kind::Eq(..) => return Err(invalid("a disequality needs an explicit case split")),
            Kind::App(name, args) => {
                let [a, b] = args.as_slice() else {
                    return Err(invalid("expected two Real operands"));
                };
                let (reverse, strict) = match name.as_str() {
                    "$real.ge" => (false, false),
                    "$real.gt" => (false, true),
                    "$real.le" => (true, false),
                    "$real.lt" => (true, true),
                    _ => return Err(invalid("expected a Real comparison")),
                };
                let relation = if strict ^ negated.is_some() {
                    Strict
                } else {
                    Weak
                };
                if reverse {
                    (b, a, relation)
                } else {
                    (a, b, relation)
                }
            }
            _ => return Err(invalid("expected a Real equation or order comparison")),
        };
        let mut poly = super::normalize(a, normal, 0)?;
        poly.difference(super::normalize(b, normal, 0)?, normal.work.coefficients())?;
        if negated.is_some() {
            poly.negate(normal.work.coefficients())?;
        }
        Ok(Self { poly, relation })
    }

    pub(super) fn accumulate(
        &mut self,
        input: Self,
        weight: Rational,
        work: &mut Budget,
    ) -> Result<()> {
        if input.relation != Equal {
            match weight.sign() {
                Sign::Minus => return Err(invalid("an inequality needs a nonnegative weight")),
                Sign::NoSign => (),
                Sign::Plus if input.relation == Strict => self.relation = Strict,
                Sign::Plus if self.relation == Equal => self.relation = Weak,
                Sign::Plus => (),
            }
        }
        self.poly.add_scaled(input.poly, &weight, work)
    }

    pub(super) fn contradictory(&self) -> bool {
        match self.poly.constant_sign() {
            Some(Sign::Minus) => true,
            Some(Sign::Plus) => self.relation == Equal,
            Some(Sign::NoSign) => self.relation == Strict,
            None => false,
        }
    }

    pub(super) fn follows(&self, proof: &Self, work: &mut Budget) -> Result<bool> {
        if self.relation == Equal && proof.relation != Equal {
            return Ok(false);
        }
        for opposite in [false, true] {
            if opposite && proof.relation != Equal {
                break;
            }
            match self.poly.compare(&proof.poly, opposite, work)? {
                Some(Ordering::Greater) if self.relation != Equal => return Ok(true),
                Some(Ordering::Equal) if self.relation != Strict || proof.relation == Strict => {
                    return Ok(true);
                }
                _ => (),
            }
        }
        Ok(false)
    }
}
