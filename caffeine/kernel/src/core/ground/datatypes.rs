use super::{
    BOOL, Budget, Checked, EXPRESSION_DEPTH, Env, FALSE, Id, LIMIT, Lit, Node, Problem, TRUE,
};
use std::collections::BTreeMap;

type Domains<'a> = BTreeMap<&'a str, Option<Vec<Id>>>;

impl<'a> Problem<'a> {
    pub(super) fn exhaustiveness(&mut self, env: &'a Env, budget: &mut Budget) -> Checked<()> {
        let mut domains = BTreeMap::from([(BOOL, Some(vec![FALSE, TRUE]))]);
        for id in 2..self.terms.len() {
            let sort = self.terms[id].0;
            if env.constructors(sort).is_none() {
                continue;
            }
            self.domain(env, sort, &mut domains, 0, budget)?;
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

    // GR-COVER. Nonrecursive datatype domains over already finite fields
    // are the union of the constructors' Cartesian products. Bool seeds
    // the enumeration. Opaque sorts and recursive groups are left open.
    fn domain(
        &mut self,
        env: &'a Env,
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
        if let Some(constructors) = env.constructors(sort) {
            for ctor in constructors {
                budget.spend(1 + ctor.fields.len())?;
                for field in &ctor.fields {
                    self.domain(env, field, domains, depth + 1, budget)?;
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
