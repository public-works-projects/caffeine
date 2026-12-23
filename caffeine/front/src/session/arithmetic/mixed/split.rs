//! MR-MIR1. [EiflerGleixner2024], Eifler and Gleixner, Safe and Verified
//! Gomory Mixed-Integer Cuts in a Rational Mixed-Integer Program Framework
//! (2024), arXiv v3 §3 Lemma 5. Reverse the integer sign and bound
//! orientation, then use the two checked arms.
use super::{Comparison, Fact, Proof, Relation, floor_fraction, fraction, unary};
use crate::session::arithmetic::{polynomial::gcd, source::identifier};
use caffeine_kernel::{Obligation, syntax::Expr};
use num_bigint::{BigInt, Sign};

const MAX_REPLAYS: usize = 8;

pub(super) fn propose(
    goal: &Obligation,
    target: Comparison<'_>,
    facts: &[Fact<'_>],
    try_rule: &mut impl FnMut(&str) -> Option<Proof>,
) -> Option<Proof> {
    if target.relation == Relation::Equal {
        return None;
    }
    let bound = fraction(target.left)?;
    let strict = target.relation == Relation::Strict;
    let rows: Vec<_> = facts
        .iter()
        .filter_map(|(name, expr)| Some((name, Comparison::read(expr)?)))
        .collect();
    let mut remaining = MAX_REPLAYS;
    let cuts = rows.iter().flat_map(|(name, row)| {
        [false, true].into_iter().filter_map(move |reverse| {
            Some((name, Cut::read(goal, *row, target.right, strict, reverse)?))
        })
    });
    for (name, cut) in cuts {
        let Some((sign, _)) = rows.iter().find(|(_, row)| cut.sign(*row, strict)) else {
            continue;
        };
        for scaled in [false, true] {
            if !cut.has_bound(&bound, scaled) {
                continue;
            }
            remaining = remaining.checked_sub(1)?;
            if let Some(lines) = try_rule(&cut.certificate(name, sign, scaled)) {
                return Some(lines);
            }
        }
    }
    None
}

struct Cut<'a> {
    variable: &'a str,
    adjustment: &'a Expr,
    threshold: BigInt,
    residue: BigInt,
    denominator: BigInt,
}

impl<'a> Cut<'a> {
    fn read(
        goal: &Obligation,
        row: Comparison<'a>,
        target: &Expr,
        strict: bool,
        reverse: bool,
    ) -> Option<Self> {
        if !order(row.relation, strict) {
            return None;
        }
        let Expr::App(head, args) = row.right else {
            return None;
        };
        let [a, b] = args.as_slice() else { return None };
        if head != "$real.add" {
            return None;
        }
        let (cast, adjustment) = if reverse { (b, a) } else { (a, b) };
        let Expr::Name(variable) = unary(cast, "$mixed.real")? else {
            return None;
        };
        if goal.locals.get(variable).is_none_or(|s| s != "Int")
            || !identifier(variable)
            || !contains(target, cast)
        {
            return None;
        }
        let (threshold, residue, denominator) = floor_fraction(row.left)?;
        (residue.sign() == Sign::Plus).then_some(Self {
            variable,
            adjustment,
            threshold,
            residue,
            denominator,
        })
    }

    fn sign(&self, row: Comparison<'_>, strict: bool) -> bool {
        order(row.relation, strict)
            && row.right == self.adjustment
            && matches!(row.left, Expr::Name(zero) if zero == "$real.0/1")
    }

    fn has_bound(&self, (n, d): &(BigInt, BigInt), scaled: bool) -> bool {
        let k = &self.threshold + 1;
        if scaled {
            n * &self.denominator == d * &self.residue * k
        } else {
            *n == d * k
        }
    }

    fn certificate(&self, bound: &str, sign: &str, scaled: bool) -> String {
        // For f = residue/denominator, the canonical left arm has weights
        // 1/f, (1-f)/f and the right arm 1, 1/f. Scaling both by f gives
        // weights 1, 1-f and f, 1, respectively.
        let gap = &self.denominator - &self.residue;
        let (row, left, right) = if scaled {
            (
                "1".into(),
                weight(&gap, &self.denominator),
                weight(&self.residue, &self.denominator),
            )
        } else {
            (
                weight(&self.denominator, &self.residue),
                weight(&gap, &self.residue),
                "1".into(),
            )
        };
        let Self {
            variable,
            threshold,
            ..
        } = self;
        format!(
            "split({variable}, {threshold}) left {row} {bound}, {left} @guard right {right} @guard, {row} {sign}"
        )
    }
}

fn order(relation: Relation, strict: bool) -> bool {
    relation == Relation::Strict || (!strict && relation == Relation::Weak)
}

// The enclosing search has already checked the target tree's size and depth.
fn contains(target: &Expr, cast: &Expr) -> bool {
    target == cast
        || matches!(target, Expr::App(_, args) if args.iter().any(|arg| contains(arg, cast)))
}

fn weight(n: &BigInt, d: &BigInt) -> String {
    let common = gcd(n.clone(), d.clone());
    let denominator = d / &common;
    let numerator = n / common;
    if denominator == 1.into() {
        numerator.to_string()
    } else {
        format!("{numerator}/{denominator}")
    }
}
