//! R-STEPS-21. [Tinelli2022Propositional] Classical truth tables.
//! An earlier disjunction remains true after removing occurrences whose
//! complements have been proved in the same context. A validation key
//! neither supplies a fact nor licenses an opening on its own.
use crate::{key::Key, syntax::Formula};

impl<'a> Formula<'a> {
    /// Return a pivot only for the exact comparison class F ∨ ¬F.
    /// Shape only. Truth and participation are checked independently.
    pub fn lem_pivot(&self) -> Option<Formula<'a>> {
        Key::of(self).lem_pivot().map(Key::formula)
    }

    /// Compare classical alternatives, independently of the authored tree.
    pub fn same_key(&self, other: &Self) -> bool {
        Key::of(self) == Key::of(other)
    }
}

impl Key<'_> {
    // R-STEPS-26. One side of a compound excluded middle is a
    // conjunction. Its complement is flattened among the alternatives.
    pub(crate) fn lem_pivot(&self) -> Option<&Self> {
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

    pub(crate) fn conjuncts(&self) -> &[Self] {
        match self {
            Self::And(parts) => parts,
            _ => std::slice::from_ref(self),
        }
    }

    // Keep directions available for checking even if the positive
    // biconditional is hidden under negations. No directions are
    // materialized in the authored tree from these keys.
    pub(crate) fn directions(&self) -> Vec<Self> {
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

    pub(crate) fn projects(&self, target: &Self) -> bool {
        self == target || matches!(self, Self::And(xs) if xs.binary_search(target).is_ok())
    }

    // Subtract sorted sets without enumerating orientations. An
    // empty residual would be an implicit conflict, never a citation.
    pub(crate) fn removed(&self, target: &Self) -> Option<Vec<&Self>> {
        let Self::Or(source) = self else { return None };
        let keep = match target {
            Self::Or(xs) if xs.is_empty() => return None,
            Self::Or(xs) => xs.as_slice(),
            _ => std::slice::from_ref(target),
        };
        if keep.len() >= source.len() {
            return None;
        }
        let mut todo = keep.iter().peekable();
        let mut removed = vec![];
        for item in source {
            if todo.next_if_eq(&item).is_none() {
                removed.push(item);
            }
        }
        todo.next().is_none().then_some(removed)
    }
}
