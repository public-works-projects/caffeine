use super::*;
use crate::syntax::Term;
use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hash, Hasher};

#[derive(Clone, Default)]
pub(super) struct Interner<'a> {
    cells: BTreeMap<u64, Vec<(Atom<'a>, Lit)>>,
    len: usize,
}

impl<'a> Interner<'a> {
    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn find(&self, atom: &Atom<'a>, budget: &mut Budget) -> Option<Lit> {
        self.probe(atom, budget)?
    }

    pub(super) fn probe(&self, atom: &Atom<'a>, budget: &mut Budget) -> Option<Option<Lit>> {
        let (hash, size) = fingerprint(atom, budget)?;
        self.lookup(hash, size, atom, budget)
    }

    pub(super) fn intern(&mut self, atom: &Atom<'a>, budget: &mut Budget) -> Option<Lit> {
        let (hash, size) = fingerprint(atom, budget)?;
        if let Some(id) = self.lookup(hash, size, atom, budget)? {
            return Some(id);
        }
        let id = self.len.checked_mul(2)?;
        budget.charge(size.checked_add(self.index_work())?)?;
        self.cells.entry(hash).or_default().push((atom.clone(), id));
        self.len = self.len.checked_add(1)?;
        Some(id)
    }

    fn lookup(
        &self,
        hash: u64,
        size: usize,
        atom: &Atom<'a>,
        budget: &mut Budget,
    ) -> Option<Option<Lit>> {
        // Index only fixed-size fingerprints. Charge comparisons of actual
        // atom payloads separately, including any fingerprint collisions.
        budget.charge(self.index_work())?;
        if let Some(bucket) = self.cells.get(&hash) {
            for (candidate, id) in bucket {
                budget.charge(size)?;
                if candidate == atom {
                    return Some(Some(*id));
                }
            }
        }
        Some(None)
    }

    fn index_work(&self) -> usize {
        ((self.cells.len() | 1).ilog2() as usize + 1) * 8
    }
}

fn fingerprint(atom: &Atom<'_>, budget: &mut Budget) -> Option<(u64, usize)> {
    let mut hash = DefaultHasher::new();
    budget.charge(1)?;
    let size = match atom {
        Atom::Predicate(term) => {
            0u8.hash(&mut hash);
            hash_term(term, &mut hash, budget)?.checked_add(1)?
        }
        Atom::Equal(left, right) => {
            1u8.hash(&mut hash);
            hash_term(left, &mut hash, budget)?
                .checked_add(hash_term(right, &mut hash, budget)?)?
                .checked_add(1)?
        }
    };
    Some((hash.finish(), size))
}

fn hash_term(term: &Term<'_>, hash: &mut DefaultHasher, budget: &mut Budget) -> Option<usize> {
    let mut size = term.name.len().checked_add(2)?;
    budget.charge(size)?;
    term.name.hash(hash);
    term.args.is_some().hash(hash);
    if let Some(args) = &term.args {
        (args.len() as u64).hash(hash);
        for arg in args {
            size = size.checked_add(hash_term(arg, hash, budget)?)?;
        }
    }
    Some(size)
}
