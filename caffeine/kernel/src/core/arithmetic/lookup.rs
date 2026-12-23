//! TERM-WHOLE. Identity of a whole committed decrease statement.
use super::{
    Failure, Result,
    budget::Budget,
    normalize::{INT, Normalizer},
    polynomial::Polynomial,
};
use crate::core::{BOOL, Kind, Term};
use std::cmp::Ordering;

const MAX_BOOLEAN_NODES: usize = 512;
const MAX_DEPTH: usize = 128;
const MAX_KEY_UNITS: usize = 16_384;

#[derive(Clone, Default)]
pub(crate) struct Lookup {
    work: Budget,
}

impl Lookup {
    /// Return the first matching index among the visible, checked statement occurrences.
    pub(crate) fn first_match<'a>(
        &mut self,
        earlier: impl ExactSizeIterator<Item = &'a Term>,
        decrease: &Term,
    ) -> Result<Option<usize>> {
        self.work.spend(1)?;
        if earlier.len() == 0 {
            return Ok(None);
        }
        let mut normal = Normalizer::new(&mut self.work);
        let Some(target) = statement_key(decrease, &mut normal)? else {
            return Ok(None);
        };
        // Each candidate shares the target's atom IDs. Candidates cannot
        // exhaust the per-comparison atom table by leaving old atoms behind.
        let target_atoms = normal.atom_count();
        for (index, occurrence) in earlier.enumerate() {
            normal.work.spend(1)?;
            let candidate = statement_key(occurrence, &mut normal)?;
            normal.truncate_atoms(target_atoms);
            if let Some(key) = candidate
                && target.compare(&key, normal.work)? == Ordering::Equal
            {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Connective {
    And,
    Or,
}

enum Formula<'a> {
    Order(bool, &'a Term, &'a Term),
    Join(Connective, &'a Term, &'a Term),
}

fn formula(term: &Term) -> Option<Formula<'_>> {
    if term.sort() != BOOL {
        return None;
    }
    if let Some((a, b)) = term.as_or() {
        return Some(Formula::Join(Connective::Or, a, b));
    }
    if let Some((a, b)) = term.as_negation().and_then(Term::as_or) {
        return Some(Formula::Join(
            Connective::And,
            a.as_negation()?,
            b.as_negation()?,
        ));
    }
    let Kind::App(name, args) = term.kind() else {
        return None;
    };
    let [left, right] = args.as_slice() else {
        return None;
    };
    if left.sort() != INT || right.sort() != INT {
        return None;
    }
    match name.as_str() {
        "$int.lt" => Some(Formula::Order(true, left, right)),
        "$int.le" => Some(Formula::Order(false, left, right)),
        "$int.gt" => Some(Formula::Order(true, right, left)),
        "$int.ge" => Some(Formula::Order(false, right, left)),
        _ => None,
    }
}

// Check the Boolean shape before normalizing either operand. An unrelated
// formula with an unsupported leaf never triggers polynomial expansion.
fn supported(term: &Term, depth: usize, nodes: &mut usize, work: &mut Budget) -> Result<bool> {
    work.spend(1)?;
    *nodes = nodes.checked_sub(1).ok_or(Failure::Limit)?;
    if depth >= MAX_DEPTH {
        return Err(Failure::Limit);
    }
    match formula(term) {
        Some(Formula::Order(..)) => Ok(true),
        Some(Formula::Join(_, a, b)) => {
            Ok(supported(a, depth + 1, nodes, work)? && supported(b, depth + 1, nodes, work)?)
        }
        None => Ok(false),
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    shape: Shape,
    units: usize,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Shape {
    Order(bool, Polynomial, Polynomial),
    Join(Connective, Vec<Key>),
}

impl Key {
    fn compare(&self, other: &Self, work: &mut Budget) -> Result<Ordering> {
        work.spend(self.units + other.units)?;
        Ok(self.cmp(other))
    }
}

fn statement_key(term: &Term, normal: &mut Normalizer<'_>) -> Result<Option<Key>> {
    let mut nodes = MAX_BOOLEAN_NODES;
    if !supported(term, 0, &mut nodes, normal.work)? {
        return Ok(None);
    }
    let mut remaining = MAX_KEY_UNITS;
    match key(term, normal, &mut remaining) {
        Ok(key) => Ok(Some(key)),
        Err(Failure::Invalid(_)) => Ok(None),
        Err(Failure::Limit) => Err(Failure::Limit),
    }
}

fn key(term: &Term, normal: &mut Normalizer<'_>, remaining: &mut usize) -> Result<Key> {
    normal.work.spend(1)?;
    *remaining = remaining.checked_sub(1).ok_or(Failure::Limit)?;
    let (shape, units) = match formula(term).expect("preflight checked formula shape") {
        Formula::Order(strict, a, b) => {
            // AR-NORM adapts [GregoireMahboubi2005], Grégoire and Mahboubi,
            // TPHOLs 2005 §3.2, to sparse polynomial keys with typed atoms.
            // Normalize operands separately and retain the comparison itself.
            let a = normal.integer(a, 0)?;
            let b = normal.integer(b, 0)?;
            let units = a.key_units(normal.work)? + b.key_units(normal.work)?;
            *remaining = remaining.checked_sub(units).ok_or(Failure::Limit)?;
            (Shape::Order(strict, a, b), units)
        }
        Formula::Join(connective, a, b) => {
            let mut children = Vec::new();
            flatten(a, connective, normal, remaining, &mut children)?;
            flatten(b, connective, normal, remaining, &mut children)?;
            sort(&mut children, normal.work)?;
            let units = children.iter().map(|child| child.units).sum();
            (Shape::Join(connective, children), units)
        }
    };
    Ok(Key {
        shape,
        units: 1 + units,
    })
}

fn flatten(
    term: &Term,
    connective: Connective,
    normal: &mut Normalizer<'_>,
    remaining: &mut usize,
    out: &mut Vec<Key>,
) -> Result<()> {
    if let Some(Formula::Join(kind, a, b)) = formula(term)
        && kind == connective
    {
        normal.work.spend(1)?;
        flatten(a, connective, normal, remaining, out)?;
        flatten(b, connective, normal, remaining, out)?;
    } else {
        out.push(key(term, normal, remaining)?);
    }
    Ok(())
}

// Small, bounded lists allow a fallible sort. Debit comparisons before
// doing them, with no more traversal or swaps after the budget runs out.
fn sort(children: &mut [Key], work: &mut Budget) -> Result<()> {
    for end in 1..children.len() {
        let mut i = end;
        while i > 0 && children[i - 1].compare(&children[i], work)? == Ordering::Greater {
            children.swap(i - 1, i);
            i -= 1;
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn sorting_exhaustion_prevents_an_unbudgeted_swap() {
    let key = |strict| Key {
        shape: Shape::Order(strict, Polynomial::default(), Polynomial::default()),
        units: 1,
    };
    let mut children = [key(true), key(false)];
    let mut work = Budget::new();
    assert!(matches!(work.spend(usize::MAX), Err(Failure::Limit)));
    assert!(matches!(
        sort(&mut children, &mut work),
        Err(Failure::Limit)
    ));
    assert!(children[0] > children[1]);
}
