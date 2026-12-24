//! R-STEPS-02. [PopescuRosu2015] Popescu and Roșu, Term-Generic Logic,
//! §§2.3–2.4, Lemma 2.7(2). Local derivation: abstract the changed slots with
//! two fresh variables, one per direction. Filling them with (s,t) or (t,s)
//! induces the same valuation when s = t. There are no binders in atoms.
use crate::syntax::{Atom, Formula, Term};

/// Compare sorted, binder-free atoms directly. A whole-term swap consumes
/// the slot, so a replacement cannot itself be rewritten in the same step.
pub(crate) fn matches(before: &Atom, after: &Atom, reason: &Atom) -> bool {
    let Atom::Equal(s, t) = reason else {
        return false;
    };
    if before == after {
        return false;
    }
    match (before, after) {
        (Atom::Predicate(a), Atom::Predicate(b)) => related(a, b, s, t),
        (Atom::Equal(a, b), Atom::Equal(c, d)) => related(a, c, s, t) && related(b, d, s, t),
        _ => false,
    }
}

fn related(a: &Term, b: &Term, s: &Term, t: &Term) -> bool {
    if a == b || (a == s && b == t) || (a == t && b == s) {
        return true;
    }
    let (Some(xs), Some(ys)) = (&a.args, &b.args) else {
        return false;
    };
    a.name == b.name && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| related(x, y, s, t))
}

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
pub(crate) fn grouped(a: &Formula, b: &Formula) -> bool {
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
