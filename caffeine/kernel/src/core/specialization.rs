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
    bytes_left: usize,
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
        let mut substitution = Substitution {
            bytes_left: 1024 * 1024,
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
    // R-SORT-01. Bound the sum of expanded keys as well as each sort.
    // A repeated formal can otherwise amplify one small application.
    fn substitute(&mut self, name: &str) -> Result<String> {
        let expanded = Applied::substitute(name, &self.sorts)
            .ok_or_else(|| self.pos.error("invalid or oversized sort specialization"))?;
        self.bytes_left = self.bytes_left.checked_sub(expanded.len()).ok_or_else(|| {
            self.pos
                .error("sort specialization exceeds the replay budget")
        })?;
        Ok(expanded)
    }

    fn term(&mut self, t: &Term) -> Result<Term> {
        let kind = match t.kind() {
            Kind::Local(_) => return Err(self.pos.error("free local in an admitted scheme")),
            Kind::Bound(i) => Kind::Bound(*i),
            Kind::False => Kind::False,
            Kind::Eq(x, y) => Kind::Eq(self.term(x)?, self.term(y)?),
            Kind::Imp(x, y) => Kind::Imp(self.term(x)?, self.term(y)?),
            Kind::Or(x, y) => Kind::Or(self.term(x)?, self.term(y)?),
            Kind::Forall(sort, body) => {
                Kind::Forall(self.substitute(sort)?.into(), self.term(body)?)
            }
            Kind::App(name, terms) => {
                let args = terms
                    .iter()
                    .map(|x| self.term(x))
                    .collect::<Result<Vec<_>>>()?;
                // Boolean conditionals lower to connectives in the caller.
                if name.starts_with("$ite.") {
                    return self.env.lower_conditional(args, self.pos);
                }
                // Bare function names and internal primitive keys never
                // denote formal sorts.
                let name = if name.contains('[') {
                    self.substitute(name)?
                } else {
                    name.to_owned()
                };
                Kind::App(name, args)
            }
        };
        Ok(Term::new(self.substitute(t.sort())?, kind))
    }
}
