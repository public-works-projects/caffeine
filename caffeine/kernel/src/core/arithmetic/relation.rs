use super::budget::Budget;
use super::normalize::Normalizer;
use super::polynomial::Polynomial;
use super::{Result, invalid};
use crate::core::{BOOL, Kind, Term};
use num_bigint::{BigInt, Sign};

pub(super) struct Row {
    pub(super) polynomial: Polynomial,
    pub(super) equal: bool,
}

impl Row {
    pub(super) fn equal(polynomial: Polynomial) -> Self {
        Self {
            polynomial,
            equal: true,
        }
    }

    pub(super) fn lower(polynomial: Polynomial) -> Self {
        Self {
            polynomial,
            equal: false,
        }
    }

    pub(super) fn zero() -> Self {
        Self::equal(Polynomial::default())
    }

    pub(super) fn nonnegative(self) -> Result<Polynomial> {
        if self.equal {
            Err(invalid("arithmetic rule requires an order comparison"))
        } else {
            Ok(self.polynomial)
        }
    }

    pub(super) fn equality(self) -> Result<Polynomial> {
        if self.equal {
            Ok(self.polynomial)
        } else {
            Err(invalid("arithmetic rule requires an equality"))
        }
    }

    fn contradictory(&self) -> bool {
        match self.polynomial.constant_sign() {
            Some(Sign::Minus) => true,
            Some(Sign::Plus) => self.equal,
            _ => false,
        }
    }
}

pub(super) enum Goal {
    False,
    Row(Row),
}

impl Goal {
    pub(super) fn check(&self, proof: &Row, work: &mut Budget) -> Result<()> {
        let valid = match self {
            Self::False => proof.contradictory(),
            Self::Row(target) => target.follows(proof, work)?,
        };
        if valid {
            Ok(())
        } else {
            Err(invalid(
                "arithmetic result does not entail the stated conclusion",
            ))
        }
    }
}

impl Row {
    fn follows(&self, proof: &Self, work: &mut Budget) -> Result<bool> {
        if self.equal && !proof.equal {
            return Ok(false);
        }
        let weaken = !self.equal;
        if self
            .polynomial
            .agrees(&proof.polynomial, false, weaken, work)?
        {
            return Ok(true);
        }
        if proof.equal {
            return self
                .polynomial
                .agrees(&proof.polynomial, true, weaken, work);
        }
        Ok(false)
    }
}

impl Normalizer<'_> {
    pub(super) fn goal(&mut self, term: &Term) -> Result<Goal> {
        if matches!(term.kind(), Kind::False) {
            Ok(Goal::False)
        } else {
            self.row(term).map(Goal::Row)
        }
    }

    // R-ARITH-01 / AR-REL uses discreteness of Int. After orientation a
    // strict bound p > 0 is p - 1 >= 0, and negation reverses orientation
    // and exchanges strict and weak bounds.
    pub(super) fn row(&mut self, term: &Term) -> Result<Row> {
        self.work.spend(1)?;
        if term.sort() != BOOL {
            return Err(invalid("arithmetic relation must be Boolean"));
        }
        let negated = term.as_negation();
        match negated.unwrap_or(term).kind() {
            Kind::Eq(a, b) if negated.is_none() => Ok(Row::equal(self.difference(a, b)?)),
            Kind::Eq(..) => Err(invalid("a disequality needs an explicit case split")),
            Kind::App(name, args) => {
                let [a, b] = args.as_slice() else {
                    return Err(invalid("arithmetic requires a binary relation"));
                };
                self.order(name, a, b, negated.is_some())
            }
            _ => Err(invalid(
                "expected a ground integer equation or order comparison",
            )),
        }
    }

    fn order(&mut self, name: &str, a: &Term, b: &Term, negated: bool) -> Result<Row> {
        let (reverse, strict) = match name {
            "$int.ge" => (false, false),
            "$int.gt" => (false, true),
            "$int.le" => (true, false),
            "$int.lt" => (true, true),
            _ => return Err(invalid("expected an integer order comparison")),
        };
        let (left, right) = if reverse ^ negated { (b, a) } else { (a, b) };
        let mut polynomial = self.difference(left, right)?;
        if strict ^ negated {
            polynomial.add_term(Vec::new(), BigInt::from(-1), self.work)?;
        }
        Ok(Row::lower(polynomial))
    }

    fn difference(&mut self, a: &Term, b: &Term) -> Result<Polynomial> {
        let mut difference = self.integer(a, 0)?;
        let right = self.integer(b, 0)?;
        difference.difference(right, self.work)?;
        Ok(difference)
    }
}
