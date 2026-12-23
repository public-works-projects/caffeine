//! SORT-USE. [BlanchettePaskevich2013] Blanchette & Paskevich,
//! TFF1 (2013), §§2–3. Apply the complete tuple simultaneously, including
//! the types of bound variables. Distinct formals can have equal actuals.
use super::{Env, Kind, Term};
use crate::Result;
use crate::syntax::{Applied, Pos};
use std::collections::BTreeMap;

struct Substitution<'a> {
    sorts: BTreeMap<&'a str, &'a str>,
    env: &'a Env,
    pos: Pos,
}

impl Env {
    pub(crate) fn specialize(
        &self,
        statement: &Term,
        formals: &[String],
        call: &Applied<'_>,
        pos: Pos,
    ) -> Result<Term> {
        if formals.len() != call.args.len() {
            return Err(pos.error(format!(
                "'{}' expects {} sort arguments, got {}",
                call.head,
                formals.len(),
                call.args.len()
            )));
        }
        if formals.is_empty() {
            return Ok(statement.clone());
        }
        for sort in &call.args {
            if !self.is_sort(sort) {
                return Err(pos.error(format!("unknown sort '{sort}'")));
            }
        }
        let substitution = Substitution {
            sorts: formals
                .iter()
                .map(String::as_str)
                .zip(call.args.iter().copied())
                .collect(),
            env: self,
            pos,
        };
        let instance = substitution.term(statement)?;
        instance.require_size(0, pos)?;
        Ok(instance)
    }
}

impl Substitution<'_> {
    fn sort(&self, name: &str) -> String {
        self.sorts.get(name).copied().unwrap_or(name).to_owned()
    }

    fn symbol(&self, name: &str) -> Result<String> {
        if !name.contains('[') {
            return Ok(name.to_owned());
        }
        let applied = Applied::parse(name)
            .ok_or_else(|| self.pos.error("invalid sort arguments on a function"))?;
        let args = applied
            .args
            .iter()
            .map(|a| self.sort(a))
            .collect::<Vec<_>>();
        Ok(Applied::key(applied.head, &args))
    }

    fn term(&self, t: &Term) -> Result<Term> {
        let kind = match t.kind() {
            Kind::Local(_) => return Err(self.pos.error("free local in an admitted scheme")),
            Kind::Bound(i) => Kind::Bound(*i),
            Kind::False => Kind::False,
            Kind::Eq(x, y) => Kind::Eq(self.term(x)?, self.term(y)?),
            Kind::Imp(x, y) => Kind::Imp(self.term(x)?, self.term(y)?),
            Kind::Or(x, y) => Kind::Or(self.term(x)?, self.term(y)?),
            Kind::Forall(sort, body) => Kind::Forall(self.sort(sort).into(), self.term(body)?),
            Kind::App(name, terms) => {
                let args = terms
                    .iter()
                    .map(|x| self.term(x))
                    .collect::<Result<Vec<_>>>()?;
                // Boolean conditionals lower to connectives in the caller.
                if name.starts_with("$ite.") {
                    return self.env.lower_conditional(args, self.pos);
                }
                Kind::App(self.symbol(name)?, args)
            }
        };
        Ok(Term::new(self.sort(t.sort()), kind))
    }
}
