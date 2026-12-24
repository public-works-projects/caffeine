//! R-STEPS-21. [Tinelli2022Propositional] Classical truth tables.
//! An earlier disjunction remains true after removing occurrences whose
//! complements have been proved in the same context. A validation key
//! neither supplies a fact nor licenses an opening on its own.
use crate::{key::Key, syntax::Formula};

impl Formula<'_> {
    /// Compare classical alternatives, independently of the authored tree.
    pub fn same_key(&self, other: &Self) -> bool {
        Key::of(self) == Key::of(other)
    }
}

impl Key<'_> {
    // Keep directions available for checking even if the positive
    // biconditional is hidden under negations. No directions are
    // materialized in the authored tree from these keys.
    pub(crate) fn directions(&self) -> Vec<Self> {
        let parts = match self {
            Self::And(xs) => xs.as_slice(),
            _ => std::slice::from_ref(self),
        };
        let mut result = vec![];
        for part in parts {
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

    // Subtract sorted multisets without enumerating orientations. An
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
