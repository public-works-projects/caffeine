//! R-ARITH-07. Positive denominator clearing for search only.
//! Preserve strictness separately. The checker recomputes the original
//! rational expression from the source and never sees these rows.
use super::{
    Proof, linear_line,
    polynomial::Polynomial,
    real_value::{COEFFICIENT_BITS, fraction},
    search::linear::{self, Combination},
    source::{self, rendered},
};
use caffeine_kernel::{Obligation, syntax::Expr};
use num_bigint::{BigInt, Sign};
mod nonlinear;
pub(super) use nonlinear::propose as propose_nonlinear;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Relation {
    Equal,
    Weak,
    Strict,
}
use Relation::*;

#[derive(Clone)]
pub(super) struct Row {
    pub(super) relation: Relation,
    pub(super) poly: Polynomial,
    pub(super) denominator: BigInt,
}

pub(super) struct Fact {
    pub(super) name: String,
    pub(super) origin: String,
    pub(super) row: Row,
}

struct Fraction {
    poly: Polynomial,
    denominator: BigInt,
}

impl Fraction {
    fn combine(self, other: Self, product: bool, subtract: bool) -> Option<Self> {
        let denominator = &self.denominator * &other.denominator;
        if denominator.bits() > COEFFICIENT_BITS {
            return None;
        }
        let poly = if product {
            self.poly.multiply(&other.poly)?
        } else {
            let mut p = self.poly.scale(&other.denominator)?;
            let weight = if subtract {
                -self.denominator
            } else {
                self.denominator
            };
            p.add_scaled(&other.poly, &weight)?;
            p
        };
        Some(Self { poly, denominator })
    }

    fn divide(self, n: BigInt, d: BigInt) -> Option<Self> {
        let (factor, magnitude) = if n.sign() == Sign::Minus {
            (-d, -n)
        } else {
            (d, n)
        };
        let denominator = &self.denominator * magnitude;
        if denominator.bits() > COEFFICIENT_BITS {
            return None;
        }
        Some(Self {
            poly: self.poly.scale(&factor)?,
            denominator,
        })
    }

    fn constant(n: BigInt, denominator: BigInt) -> Option<Self> {
        Some(Self {
            poly: Polynomial::constant(n)?,
            denominator,
        })
    }
}

fn polynomial(goal: &Obligation, expr: &Expr, depth: usize) -> Option<Fraction> {
    let depth = depth.checked_sub(1)?;
    match expr {
        Expr::Name(head) if head.starts_with("$real.") => {
            let (n, d) = fraction(expr)?;
            Fraction::constant(n, d)
        }
        Expr::App(head, args) if matches!(head.as_str(), "$real.add" | "$real.mul") => {
            let [a, b] = args.as_slice() else {
                return None;
            };
            polynomial(goal, a, depth)?.combine(
                polynomial(goal, b, depth)?,
                head == "$real.mul",
                false,
            )
        }
        Expr::App(head, args) if head == "$real.div" => {
            let [a, b] = args.as_slice() else {
                return None;
            };
            let Some(divisor) = polynomial(goal, b, depth).filter(|b| b.poly.is_constant()) else {
                return opaque(goal, expr);
            };
            let offset = divisor.poly.offset();
            if offset.sign() == Sign::NoSign {
                (source::sort(goal, a)? == "Real").then_some(Fraction {
                    poly: Polynomial::default(),
                    denominator: 1.into(),
                })
            } else {
                polynomial(goal, a, depth)?.divide(offset, divisor.denominator)
            }
        }
        _ => opaque(goal, expr),
    }
}

fn opaque(goal: &Obligation, expr: &Expr) -> Option<Fraction> {
    if source::sort(goal, expr)? != "Real" {
        return None;
    }
    Some(Fraction {
        poly: Polynomial::atom(rendered(goal, expr)?),
        denominator: 1.into(),
    })
}

impl Row {
    pub(super) fn read(goal: &Obligation, fact: &Expr, negate: bool) -> Option<Self> {
        let (fact, negate) = match fact {
            Expr::Imp(body, bottom) if **bottom == Expr::False => (body.as_ref(), !negate),
            _ => (fact, negate),
        };
        let (left, right, relation) = match fact {
            Expr::Eq(a, b) if !negate => (a.as_ref(), b.as_ref(), Equal),
            Expr::App(head, args) => {
                let [a, b] = args.as_slice() else {
                    return None;
                };
                let (reverse, strict) = match head.as_str() {
                    "$real.le" => (true, false),
                    "$real.lt" => (true, true),
                    "$real.ge" => (false, false),
                    "$real.gt" => (false, true),
                    _ => return None,
                };
                let tag = if strict ^ negate { Strict } else { Weak };
                if reverse ^ negate {
                    (b, a, tag)
                } else {
                    (a, b, tag)
                }
            }
            _ => return None,
        };
        let value =
            polynomial(goal, left, 24)?.combine(polynomial(goal, right, 24)?, false, true)?;
        Some(Self {
            relation,
            poly: value.poly,
            denominator: value.denominator,
        })
    }

    fn tautology(&self) -> bool {
        self.poly.is_constant()
            && match self.poly.offset().sign() {
                Sign::Plus => self.relation != Equal,
                Sign::NoSign => self.relation != Strict,
                Sign::Minus => false,
            }
    }
}

pub(super) fn facts(goal: &Obligation) -> Vec<Fact> {
    let mut facts: Vec<_> = source::ambient_facts(goal, 64)
        .filter_map(|(name, origin, term)| {
            Some(Fact {
                name,
                origin,
                row: Row::read(goal, term, false)?,
            })
        })
        .take(32)
        .collect();
    if let Some(row) = Row::read(goal, &goal.goal, true) {
        facts.push(Fact {
            name: "@goal".into(),
            origin: "Negated goal".into(),
            row,
        });
    }
    facts
}

pub(super) fn propose(goal: &Obligation, facts: &[Fact], label: &str) -> Option<Proof> {
    if Row::read(goal, &goal.goal, false).is_some_and(|row| row.tautology()) {
        let text = rendered(goal, &goal.goal)?;
        return Some(vec![format!("arith {label}: {text} by norm")]);
    }
    let mut inputs = Vec::new();
    for fact in facts {
        fact.row.inputs(&fact.name, &mut inputs)?;
    }
    let proof = linear::contradiction(&inputs)?;
    (!proof.weights.is_empty()).then(|| vec![linear_line(label, "false", &proof.weights)])
}

impl Row {
    fn inputs(&self, name: &str, inputs: &mut Vec<Combination>) -> Option<()> {
        inputs.push(Combination::real(
            name,
            self.poly.clone(),
            self.denominator.clone(),
            self.relation == Strict,
        ));
        if self.relation == Equal {
            inputs.push(Combination::real(
                name,
                self.poly.scale(&(-1).into())?,
                -&self.denominator,
                false,
            ));
        }
        Some(())
    }
}
