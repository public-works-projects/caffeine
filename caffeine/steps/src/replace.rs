//! R-STEPS-02. [PopescuRosu2015] Popescu and Roșu, Term-Generic Logic,
//! §§2.3–2.4, Lemma 2.7(2). Local derivation: abstract the changed slots with
//! two fresh variables, one per direction. Filling them with (s,t) or (t,s)
//! induces the same valuation when s = t. There are no binders in atoms.
use crate::syntax::{Atom, Term};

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
