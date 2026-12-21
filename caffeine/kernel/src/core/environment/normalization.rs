use super::{Clause, Definition, Env, Pattern};
use crate::core::{EXPRESSION_DEPTH, Kind, Term};
use crate::syntax::{Error, Pos};
use std::collections::BTreeMap;

const REDUCTION_STEPS: usize = 50_000;

impl Env {
    pub fn norm(&self, t: &Term, pos: Pos) -> Result<Term, Error> {
        Normalizer {
            env: self,
            remaining: REDUCTION_STEPS,
            pos,
        }
        .reduce(t, 0)
    }
}

impl Clause {
    pub(super) fn substitute(&self, values: &[Term]) -> Term {
        let mut replacements = BTreeMap::new();
        for (pattern, value) in self.arguments.iter().zip(values) {
            match pattern {
                Pattern::Variable(name) => {
                    replacements.insert(name.clone(), value.clone());
                }
                Pattern::Constructor { name, fields } => {
                    let (symbol, args) =
                        value.as_app().expect("known constructor during reduction");
                    debug_assert_eq!(symbol, name);
                    debug_assert_eq!(args.len(), fields.len());
                    for (field, value) in fields.iter().zip(args) {
                        replacements.insert(field.clone(), value.clone());
                    }
                }
            }
        }
        self.rhs.subst(&replacements)
    }
}

struct Normalizer<'a> {
    env: &'a Env,
    remaining: usize,
    pos: Pos,
}

impl Normalizer<'_> {
    fn reduce(&mut self, term: &Term, depth: usize) -> Result<Term, Error> {
        if self.remaining == 0 || depth >= EXPRESSION_DEPTH {
            return Err(self.pos.error("definitional normalization limit exceeded"));
        }
        self.remaining -= 1;
        let next = depth + 1;
        let kind = match term.kind() {
            Kind::App(name, args) => {
                let values = args
                    .iter()
                    .map(|arg| self.reduce(arg, next))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Some(definition) = self.env.definitions.get(name) {
                    let clause = match definition {
                        Definition::Plain(clause) => Some(clause),
                        Definition::Structural { argument, clauses } => values[*argument]
                            .as_app()
                            .and_then(|(ctor, _)| clauses.get(ctor)),
                    };
                    if let Some(clause) = clause {
                        return self.reduce(&clause.substitute(&values), next);
                    }
                }
                Kind::App(name.clone(), values)
            }
            Kind::Eq(a, b) => Kind::Eq(self.reduce(a, next)?, self.reduce(b, next)?),
            Kind::Or(a, b) => Kind::Or(self.reduce(a, next)?, self.reduce(b, next)?),
            Kind::Imp(a, b) => Kind::Imp(self.reduce(a, next)?, self.reduce(b, next)?),
            Kind::Forall(sort, body) => Kind::Forall(sort.clone(), self.reduce(body, next)?),
            _ => return Ok(term.clone()),
        };
        Ok(term.with_kind(kind))
    }
}
