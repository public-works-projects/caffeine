//! R-STEPS-21. [SMTLIBCore27], Core 2.7, :definition.
//! Compare signed truth functions while retaining the authored formula.
//! R-STEPS-26. Idempotence follows from the two Boolean truth tables.
//! Contract comparison keys only. Keep authored operands for replay.

mod same;
use crate::syntax::{Atom, Formula};
use crate::types::{Name, Symbol};

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub enum Key<'a, N = Symbol<'a>> {
    And(Vec<Self>),
    Or(Vec<Self>),
    Atom(bool, Atom<'a, N>),
    Iff(bool, Box<Self>, Box<Self>),
}

impl<'a, N: Name<'a>> Key<'a, N> {
    pub fn of(formula: &Formula<'a, N>) -> Self {
        Self::signed(formula, true).canonicalize()
    }

    fn signed(formula: &Formula<'a, N>, positive: bool) -> Self {
        match formula {
            Formula::Atomic(atom) => Self::Atom(positive, atom.clone()),
            Formula::Not(inner) => Self::signed(inner, !positive),
            Formula::False => {
                if positive {
                    Self::Or(vec![])
                } else {
                    Self::And(vec![])
                }
            }
            Formula::And(parts) | Formula::Or(parts) => {
                let conjunction = matches!(formula, Formula::And(_)) == positive;
                Self::join(
                    conjunction,
                    parts.iter().map(|part| Self::signed(part, positive)),
                )
            }
            Formula::Implies(left, right) => Self::join(
                !positive,
                [Self::signed(left, !positive), Self::signed(right, positive)],
            ),
            Formula::Iff(left, right) => Self::Iff(
                positive,
                Box::new(Self::signed(left, true)),
                Box::new(Self::signed(right, true)),
            ),
        }
    }

    // Remove identities and collapse singletons before collecting maximal
    // groups. This exposes like groups even across a collapsed unlike group.
    // The first pass retains nesting, so it never collects flattened suffixes.
    fn join(conjunction: bool, parts: impl IntoIterator<Item = Self>) -> Self {
        let mut retained = parts
            .into_iter()
            .filter(|part| match (conjunction, part) {
                (true, Self::And(inner)) | (false, Self::Or(inner)) => !inner.is_empty(),
                _ => true,
            })
            .collect::<Vec<_>>();
        if retained.len() == 1 {
            retained.pop().unwrap()
        } else if conjunction {
            Self::And(retained)
        } else {
            Self::Or(retained)
        }
    }

    fn canonicalize(self) -> Self {
        match self {
            Self::And(parts) => Self::flatten(true, parts),
            Self::Or(parts) => Self::flatten(false, parts),
            Self::Iff(sign, left, right) => Self::Iff(
                sign,
                Box::new(left.canonicalize()),
                Box::new(right.canonicalize()),
            ),
            atom => atom,
        }
    }

    fn flatten(conjunction: bool, parts: Vec<Self>) -> Self {
        let mut group = Vec::new();
        for part in parts {
            part.collect(conjunction, &mut group);
        }
        Self::ordered(conjunction, group)
    }

    fn collect(self, conjunction: bool, out: &mut Vec<Self>) {
        match (conjunction, self) {
            (true, Self::And(parts)) | (false, Self::Or(parts)) => {
                for part in parts {
                    part.collect(conjunction, out);
                }
            }
            // Deduplication inside the opposite connective can expose
            // another group of our kind. Its members are already canonical.
            (_, part) => match (conjunction, part.canonicalize()) {
                (true, Self::And(parts)) | (false, Self::Or(parts)) => out.extend(parts),
                (_, part) => out.push(part),
            },
        }
    }

    fn ordered(conjunction: bool, mut group: Vec<Self>) -> Self {
        group.sort_unstable();
        group.dedup();
        if group.len() == 1 {
            group.pop().unwrap()
        } else if conjunction {
            Self::And(group)
        } else {
            Self::Or(group)
        }
    }

    /// Complement a canonical key. Swapping both group kinds leaves adjacent
    /// unlike groups unlike and exchanges their neutral constants.
    pub fn negated(&self) -> Self {
        match self {
            Self::And(parts) => Self::ordered(false, parts.iter().map(Self::negated).collect()),
            Self::Or(parts) => Self::ordered(true, parts.iter().map(Self::negated).collect()),
            Self::Atom(sign, atom) => Self::Atom(!sign, atom.clone()),
            Self::Iff(sign, left, right) => Self::Iff(!sign, left.clone(), right.clone()),
        }
    }

    /// Construct a formula for describing a key in a requirement.
    pub fn formula(&self) -> Formula<'a, N> {
        match self {
            Self::And(parts) if parts.is_empty() => Formula::Not(Box::new(Formula::False)),
            Self::Or(parts) if parts.is_empty() => Formula::False,
            Self::And(parts) => Formula::And(parts.iter().map(Self::formula).collect()),
            Self::Or(parts) => Formula::Or(parts.iter().map(Self::formula).collect()),
            Self::Atom(sign, atom) => Self::signed_formula(*sign, Formula::Atomic(atom.clone())),
            Self::Iff(sign, left, right) => Self::signed_formula(
                *sign,
                Formula::Iff(Box::new(left.formula()), Box::new(right.formula())),
            ),
        }
    }

    fn signed_formula(positive: bool, formula: Formula<'a, N>) -> Formula<'a, N> {
        if positive {
            formula
        } else {
            Formula::Not(Box::new(formula))
        }
    }
}

#[cfg(test)]
mod tests;
