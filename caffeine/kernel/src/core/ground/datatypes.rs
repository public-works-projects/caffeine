use super::{
    BOOL, Budget, Checked, EXPRESSION_DEPTH, Env, FALSE, Id, LIMIT, Lit, MAX_TERMS, Node, Problem,
    TRUE,
};
use crate::syntax::Constructor;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

// R-SORT-02. Keep each ground datatype application at its exact sort key.
// Cache its specialized constructors once per ground checking operation.
pub(super) struct Carriers<'env> {
    env: &'env Env,
    records: BTreeMap<String, Cow<'env, [Constructor]>>,
}

impl<'env> Carriers<'env> {
    pub(super) fn new(env: &'env Env) -> Self {
        Self {
            env,
            records: BTreeMap::new(),
        }
    }

    fn get(&self, sort: &str) -> Option<&[Constructor]> {
        self.records.get(sort).map(Cow::as_ref)
    }

    fn load(&mut self, sort: &str, budget: &mut Budget) -> Checked<Option<&[Constructor]>> {
        if !self.records.contains_key(sort) && self.env.is_datatype(sort) {
            if self.records.len() == MAX_TERMS {
                return Err(LIMIT);
            }
            budget.spend(sort.len())?;
            let constructors = self.env.constructors(sort).ok_or(LIMIT)?;
            if let Cow::Owned(records) = &constructors {
                for ctor in records {
                    budget.spend(1 + ctor.name.len())?;
                    for field in &ctor.fields {
                        budget.spend(1 + field.len())?;
                    }
                }
            }
            self.records.insert(sort.into(), constructors);
        }
        Ok(self.get(sort))
    }

    pub(super) fn is_constructor(
        &mut self,
        sort: &str,
        name: &str,
        budget: &mut Budget,
    ) -> Checked<bool> {
        let Some(constructors) = self.load(sort, budget)? else {
            return Ok(false);
        };
        budget.spend(constructors.len())?;
        Ok(constructors.iter().any(|ctor| ctor.name == name))
    }

    // Complete the reachable tables before coverage borrows any names.
    pub(super) fn prepare<'a>(
        &mut self,
        observed: impl Iterator<Item = &'a str>,
        budget: &mut Budget,
    ) -> Checked<()> {
        let env = self.env;
        let mut pending = BTreeSet::new();
        for sort in observed {
            if !pending.contains(sort) && env.is_datatype(sort) {
                budget.spend(sort.len())?;
                pending.insert(sort.to_owned());
            }
        }
        let mut expanded = BTreeSet::new();
        while let Some(sort) = pending.pop_first() {
            let records = self.load(&sort, budget)?.ok_or(LIMIT)?;
            expanded.insert(sort);
            for ctor in records {
                budget.spend(1 + ctor.fields.len())?;
                for field in &ctor.fields {
                    if !expanded.contains(field)
                        && !pending.contains(field)
                        && env.is_datatype(field)
                    {
                        if expanded.len() + pending.len() == MAX_TERMS {
                            return Err(LIMIT);
                        }
                        pending.insert(field.clone());
                    }
                }
            }
        }
        Ok(())
    }
}

type Domains<'a> = BTreeMap<&'a str, Option<Vec<Id>>>;

impl<'a> Problem<'a> {
    pub(super) fn exhaustiveness(
        &mut self,
        carriers: &'a Carriers<'_>,
        budget: &mut Budget,
    ) -> Checked<()> {
        let mut domains = BTreeMap::from([(BOOL, Some(vec![FALSE, TRUE]))]);
        for id in 2..self.terms.len() {
            let sort = self.terms[id].0;
            if carriers.get(sort).is_none() {
                continue;
            }
            self.domain(carriers, sort, &mut domains, 0, budget)?;
            let Some(values) = domains[sort].as_ref() else {
                self.partial_datatypes = true;
                continue;
            };
            if matches!(self.terms[id].1, Node::App(_, _, true)) {
                continue;
            }
            budget.spend(values.len())?;
            let mut clause = Vec::new();
            for &value in values {
                clause.push(Lit(self.intern(BOOL, Node::Eq(id, value), None)?, true));
            }
            self.clauses.push(clause);
        }
        Ok(())
    }

    // GR-COVER. Apply the finite-product rule to specialized constructor
    // tables. Bool seeds enumeration. Opaque and cyclic domains stay open.
    fn domain(
        &mut self,
        carriers: &'a Carriers<'_>,
        sort: &'a str,
        domains: &mut Domains<'a>,
        depth: usize,
        budget: &mut Budget,
    ) -> Checked<()> {
        if domains.contains_key(sort) {
            return Ok(());
        }
        if depth >= EXPRESSION_DEPTH {
            return Err(LIMIT);
        }
        // Reentering this sort through any constructor path exposes a
        // recursive domain. Keep the provisional None along that path.
        domains.insert(sort, None);
        let mut values = Vec::new();
        if let Some(constructors) = carriers.get(sort) {
            for ctor in constructors {
                budget.spend(1 + ctor.fields.len())?;
                for field in &ctor.fields {
                    self.domain(carriers, field, domains, depth + 1, budget)?;
                    if domains.get(field.as_str()).is_none_or(Option::is_none) {
                        return Ok(());
                    }
                }
                let mut tuples = vec![Vec::new()];
                for field in &ctor.fields {
                    let field_values = domains[field.as_str()]
                        .as_ref()
                        .expect("finite fields checked");
                    tuples = Self::extend_tuples(tuples, field_values, budget)?;
                }
                for tuple in tuples {
                    values.push(self.intern(sort, Node::App(&ctor.name, tuple, true), None)?);
                }
            }
        }
        domains.insert(sort, (!values.is_empty()).then_some(values));
        Ok(())
    }

    fn extend_tuples(
        tuples: Vec<Vec<Id>>,
        values: &[Id],
        budget: &mut Budget,
    ) -> Checked<Vec<Vec<Id>>> {
        let mut extended = Vec::new();
        for tuple in tuples {
            budget.spend((tuple.len() + 1) * values.len())?;
            for &value in values {
                let mut next = tuple.clone();
                next.push(value);
                extended.push(next);
            }
        }
        Ok(extended)
    }
}
