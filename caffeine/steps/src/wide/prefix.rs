//! Original cells of a recently checked scope. Extensions preserve the
//! exact input order, atom namespace and source omission budget.
//! Each attempt clones originals before marking or adding definitions.
use super::*;
use std::cell::RefCell;
use std::collections::VecDeque;

#[derive(Default)]
pub(crate) struct Prefixes<'a> {
    formulas: Cache,
    sites: VecDeque<Snapshot<'a>>,
}

#[derive(Clone)]
struct Snapshot<'a> {
    scope: usize,
    ids: Vec<usize>,
    compiler: Compiler<'a>,
    data: Database,
    clauses: usize,
    slots: usize,
    copy_work: usize,
}

pub(crate) struct Input<'p, 'a> {
    pub prefixes: &'p RefCell<Prefixes<'a>>,
    pub scope: usize,
    pub ids: &'p [usize],
    pub rows: &'p [&'p Formula<'a>],
}

impl<'p, 'a> Input<'p, 'a> {
    pub(super) fn load(
        &self,
        budget: &mut Budget,
    ) -> Option<(Compiler<'a>, Database, Vec<&'p Formula<'a>>)> {
        let mut prefixes = self.prefixes.borrow_mut();
        let clauses = budget.clauses;
        let slots = budget.slots;
        let prior = prefixes.sites.iter().rev().find(|old| {
            old.scope == self.scope
                && self.ids.starts_with(&old.ids)
                && old.clauses <= clauses
                && old.slots <= slots
        });
        let (mut compiler, mut data, start) = if let Some(old) = prior {
            budget.charge(old.copy_work)?;
            budget.clauses -= old.clauses;
            budget.slots -= old.slots;
            (old.compiler.clone(), old.data.clone(), old.ids.len())
        } else {
            (
                Compiler::with_cache(prefixes.formulas.clone()),
                Database::default(),
                0,
            )
        };
        let mut included = self.rows[..start].to_vec();
        included.extend(data.load_from(self.rows, start, &mut compiler, budget)?);
        if included.len() == self.rows.len() && start < self.rows.len() {
            prefixes.remember(Snapshot {
                scope: self.scope,
                ids: self.ids.to_vec(),
                compiler: compiler.clone(),
                copy_work: 1 + data.weight() + self.ids.len(),
                data: data.clone(),
                clauses: clauses - budget.clauses,
                slots: slots - budget.slots,
            });
        }
        Some((compiler, data, included))
    }
}

impl<'a> Prefixes<'a> {
    fn remember(&mut self, snapshot: Snapshot<'a>) {
        // Scopes with different ordered views cannot share provenance.
        self.sites.retain(|old| old.scope != snapshot.scope);
        if self.sites.len() == 8 {
            self.sites.pop_front();
        }
        self.sites.push_back(snapshot);
    }
}
