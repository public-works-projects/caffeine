//! R-STEPS-21. [Tinelli2022Propositional] Classical truth tables.
//! An earlier disjunction remains true after removing occurrences whose
//! complements have been proved in the same context. A validation key
//! neither supplies a fact nor licenses an opening on its own.
use crate::types::Name;
use crate::{key::Key, syntax::Formula};

impl<'a, N: Name<'a>> Formula<'a, N> {
    /// Return a pivot only for the exact comparison class F ∨ ¬F.
    /// Shape only. Truth and participation are checked independently.
    pub fn lem_pivot(&self) -> Option<Self> {
        Key::of(self).lem_pivot().map(Key::formula)
    }
}

impl Formula<'_> {
    /// Compare classical alternatives, independently of the authored tree.
    pub fn same_key(&self, other: &Self) -> bool {
        Key::of(self) == Key::of(other)
    }
}

impl<'a, N: Name<'a>> Key<'a, N> {
    // R-STEPS-26. One side of a compound excluded middle is a
    // conjunction. Its complement is flattened among the alternatives.
    pub fn lem_pivot(&self) -> Option<&Self> {
        if matches!(self, Self::And(parts) if parts.is_empty()) {
            return Some(self);
        }
        let Self::Or(parts) = self else { return None };
        if let [left, right] = parts.as_slice()
            && left.negated() == *right
        {
            return Some(right);
        }
        parts.iter().enumerate().find_map(|(i, candidate)| {
            let Self::And(members) = candidate else {
                return None;
            };
            if members.len() + 1 != parts.len() {
                return None;
            }
            let Self::Or(rest) = candidate.negated() else {
                return None;
            };
            (rest[..i] == parts[..i] && rest[i..] == parts[i + 1..]).then_some(candidate)
        })
    }

    pub fn conjuncts(&self) -> &[Self] {
        match self {
            Self::And(parts) => parts,
            _ => std::slice::from_ref(self),
        }
    }

    // Keep directions available for checking even if the positive
    // biconditional is hidden under negations. No directions are
    // materialized in the authored tree from these keys.
    pub fn directions(&self) -> Vec<Self> {
        let mut result = vec![];
        for part in self.conjuncts() {
            if let Self::Iff(true, x, y) = part {
                for (a, b) in [(x, y), (y, x)] {
                    result.push(Self::of(&Formula::Implies(
                        Box::new(a.formula()),
                        Box::new(b.formula()),
                    )));
                }
            }
        }
        result.sort_unstable();
        result.dedup();
        result
    }

    pub fn projects(&self, target: &Self) -> bool {
        self == target || matches!(self, Self::And(xs) if xs.binary_search(target).is_ok())
    }
}
