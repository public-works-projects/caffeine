//! R-STEPS-28. What the judge takes for one and the same formula, as a key.
//! Beyond the authored groups, the sides of `=` and of `iff` have no order,
//! and what a group makes redundant is left out. Equal keys here are equal
//! letters in `core/letters.rs`.
use super::Key;
use crate::syntax::Atom;
use std::collections::BTreeSet;

impl<'a> Key<'a> {
    /// The same for every spelling that the judge does not tell apart.
    pub(crate) fn same(&self) -> Self {
        match self {
            Self::Atom(sign, Atom::Equal(left, right)) if left == right => Self::constant(*sign),
            Self::Atom(sign, Atom::Equal(left, right)) if left > right => {
                Self::Atom(*sign, Atom::Equal(right.clone(), left.clone()))
            }
            // `v is A` is short for `v = A(p(v), ..)`.
            Self::Atom(sign, Atom::Is(value, whole)) => {
                match value.args.is_some() && value.name == whole.name {
                    true => Self::constant(*sign),
                    false => Self::Atom(*sign, Atom::Equal(value.clone(), whole.clone())).same(),
                }
            }
            Self::Atom(..) => self.clone(),
            Self::And(parts) => Self::group(true, parts.iter().map(Self::same)),
            Self::Or(parts) => Self::group(false, parts.iter().map(Self::same)),
            Self::Iff(sign, left, right) => {
                let (left, first) = left.same().unsigned();
                let (right, second) = right.same().unsigned();
                let sign = *sign == (first == second);
                let (left, right) = if left <= right {
                    (left, right)
                } else {
                    (right, left)
                };
                // The unsigned constant is `true`.
                match (left == Self::constant(true), right == Self::constant(true)) {
                    (true, _) => right.signed_by(sign),
                    (_, true) => left.signed_by(sign),
                    _ => Self::Iff(sign, Box::new(left), Box::new(right)),
                }
            }
        }
    }

    /// `true` or `false`.
    pub(crate) fn constant(value: bool) -> Self {
        match value {
            true => Self::And(vec![]),
            false => Self::Or(vec![]),
        }
    }

    fn signed_by(self, sign: bool) -> Self {
        if sign { self } else { self.negated() }
    }

    // One of the two signs of a key stands for both.
    fn unsigned(self) -> (Self, bool) {
        let other = self.negated();
        if self <= other {
            (self, true)
        } else {
            (other, false)
        }
    }

    fn group(conjunction: bool, parts: impl Iterator<Item = Self>) -> Self {
        let mut members = BTreeSet::new();
        for part in parts {
            match (conjunction, part) {
                (true, Self::And(inner)) | (false, Self::Or(inner)) => members.extend(inner),
                (_, part) => _ = members.insert(part),
            }
        }
        // `false` settles an `and`, and `true` an `or`.
        let settled = Self::constant(!conjunction);
        if members.contains(&settled) {
            return settled;
        }
        // Absorption: E and (A or E) is E. Local check: if E is true both sides
        // are true, and if E is false both are false.
        let idle = |part: &Self| match (conjunction, part) {
            (true, Self::Or(inner)) | (false, Self::And(inner)) => {
                inner.iter().any(|member| members.contains(member))
            }
            _ => false,
        };
        let kept: Vec<_> = members.iter().filter(|p| !idle(p)).cloned().collect();
        Self::ordered(conjunction, kept)
    }
}
