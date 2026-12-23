//! MR-ISINT. [SMTLIBRealsInts27], SMT-LIB Reals_Ints 2.7, :definition.
//! Select direct residual checks and exact image equivalences for replay.
use super::{Fact, floor_fraction, unary};
use caffeine_kernel::syntax::Expr;
use num_bigint::Sign;

#[derive(Clone, Copy)]
pub(super) enum Claim<'a> {
    Predicate(&'a Expr, bool),
    FloorImage(&'a Expr, bool),
}

impl<'a> Claim<'a> {
    pub(super) fn read(formula: &'a Expr) -> Option<Self> {
        if let Some((x, positive)) = predicate(formula) {
            return Some(Self::Predicate(x, positive));
        }
        let (inner, positive) = polarity(formula);
        let Expr::Eq(a, b) = inner else { return None };
        [(a.as_ref(), b.as_ref()), (b.as_ref(), a.as_ref())]
            .into_iter()
            .find_map(|(x, embed)| floor_image(x, embed).then_some(Self::FloorImage(x, positive)))
    }

    pub(super) fn literal(self) -> bool {
        let Self::Predicate(x, positive) = self else {
            return false;
        };
        if unary(x, "$mixed.real").is_some() {
            return positive;
        }
        floor_fraction(x)
            .is_some_and(|(_, residue, _)| (residue.sign() == Sign::NoSign) == positive)
    }

    pub(super) fn reference(self, facts: &[Fact<'_>]) -> Option<String> {
        let (name, _) = facts.iter().find(|(_, fact)| match self {
            Self::Predicate(x, positive) => image_evidence(fact, x, positive),
            Self::FloorImage(x, positive) => predicate(fact) == Some((x, positive)),
        })?;
        Some(format!("integral_from {name}"))
    }
}

fn polarity(formula: &Expr) -> (&Expr, bool) {
    match formula {
        Expr::Imp(inner, bottom) if **bottom == Expr::False => (inner, false),
        _ => (formula, true),
    }
}

fn predicate(formula: &Expr) -> Option<(&Expr, bool)> {
    let (inner, positive) = polarity(formula);
    Some((unary(inner, "$mixed.is_integer")?, positive))
}

fn floor_image(x: &Expr, embed: &Expr) -> bool {
    unary(embed, "$mixed.real").and_then(|n| unary(n, "$mixed.floor")) == Some(x)
}

fn image_evidence(formula: &Expr, x: &Expr, positive: bool) -> bool {
    let (inner, observed) = polarity(formula);
    let Expr::Eq(a, b) = inner else { return false };
    if observed != positive {
        return false;
    }
    [(a.as_ref(), b.as_ref()), (b.as_ref(), a.as_ref())]
        .into_iter()
        .any(|(real, embed)| {
            real == x
                && if positive {
                    unary(embed, "$mixed.real").is_some()
                } else {
                    floor_image(x, embed)
                }
        })
}
