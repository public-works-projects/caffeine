//! The writer's one use of an `iff` as a replacement. The judge has no such
//! rule. It reaches the same rows by forcing.
use crate::syntax::Formula;

/// R-STEPS-17. [Tinelli2022Propositional], slide 22. On the reader's typed
/// formula tree, a swap changes one whole occurrence and stops descent there.
/// The caller must supply the checked equivalence and an eligible earlier fact.
pub(crate) fn equivalent(
    before: &Formula,
    after: &Formula,
    left: &Formula,
    right: &Formula,
) -> bool {
    !grouped(before, after) && same_or_swapped(before, after, left, right)
}

// R-STEPS-21 keeps comparison keys out of replacement. A slot must have
// the precise grouping of the cited side, even below another node.
fn grouped(a: &Formula, b: &Formula) -> bool {
    match (a, b) {
        (Formula::Atomic(x), Formula::Atomic(y)) => x == y,
        (Formula::False, Formula::False) => true,
        (Formula::Not(x), Formula::Not(y)) => grouped(x, y),
        (Formula::And(xs), Formula::And(ys)) | (Formula::Or(xs), Formula::Or(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| grouped(x, y))
        }
        (Formula::Implies(a, b), Formula::Implies(c, d))
        | (Formula::Iff(a, b), Formula::Iff(c, d)) => grouped(a, c) && grouped(b, d),
        _ => false,
    }
}

fn same_or_swapped(before: &Formula, after: &Formula, left: &Formula, right: &Formula) -> bool {
    if grouped(before, after)
        || (grouped(before, left) && grouped(after, right))
        || (grouped(before, right) && grouped(after, left))
    {
        return true;
    }
    match (before, after) {
        (Formula::Not(x), Formula::Not(y)) => same_or_swapped(x, y, left, right),
        (Formula::And(xs), Formula::And(ys)) | (Formula::Or(xs), Formula::Or(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| same_or_swapped(x, y, left, right))
        }
        (Formula::Implies(a, b), Formula::Implies(c, d))
        | (Formula::Iff(a, b), Formula::Iff(c, d)) => {
            same_or_swapped(a, c, left, right) && same_or_swapped(b, d, left, right)
        }
        _ => false,
    }
}

#[cfg(test)]
mod iff_tests;
