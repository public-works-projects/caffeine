mod closure;
mod schemes;
mod sorts;

use super::{Env, Signature, ranks::bare_name, reserved_rank_name};
use crate::syntax::{Applied, Constructor, Decl, DeclKind, Error, Pos};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
struct Datatype<'a> {
    name: &'a str,
    pos: Pos,
    params: &'a [String],
    constructors: &'a [Constructor],
}

struct Group<'e, 'd> {
    env: &'e Env,
    declarations: Vec<Datatype<'d>>,
    members: BTreeMap<&'d str, usize>,
}

impl Env {
    pub(crate) fn declare_datatypes(
        &mut self,
        declarations: &[Decl],
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<(), Error> {
        let admitted = {
            let group = Group::new(self, declarations, &fact_exists)?;
            group.validate(&fact_exists)?;
            schemes::check(&group)?;
            let concrete = group
                .declarations
                .iter()
                .enumerate()
                .filter(|(_, d)| d.params.is_empty())
                .map(|(index, d)| (d.name.to_owned(), index));
            closure::check(&group, concrete)?;
            group.declarations
        };
        for datatype in admitted {
            self.remember_datatype(datatype);
        }
        Ok(())
    }

    fn remember_datatype(&mut self, datatype: Datatype<'_>) {
        let Datatype {
            name,
            params,
            constructors,
            ..
        } = datatype;
        if params.is_empty() {
            self.sorts.insert(name.into());
        } else {
            self.datatype_params.insert(name.into(), params.to_vec());
        }
        let output = Applied::key(name, params);
        for constructor in constructors {
            if !params.is_empty() {
                self.rank_params
                    .insert(constructor.name.clone(), params.to_vec());
            }
            self.signatures.insert(
                constructor.name.clone(),
                Signature {
                    inputs: constructor.fields.clone(),
                    output: output.clone(),
                },
            );
        }
        self.datatypes.insert(name.into(), constructors.to_vec());
    }
}

impl<'e, 'd> Group<'e, 'd> {
    fn new(
        env: &'e Env,
        declarations: &'d [Decl],
        fact_exists: &impl Fn(&str) -> bool,
    ) -> Result<Self, Error> {
        let mut members = BTreeMap::new();
        let mut parsed = Vec::new();
        for decl in declarations {
            let DeclKind::Data(constructors) = &decl.kind else {
                return Err(decl.pos.error("expected a datatype declaration"));
            };
            let name = decl.name.as_str();
            if fact_exists(name) || members.insert(name, parsed.len()).is_some() {
                return Err(decl.pos.error(format!("duplicate declaration '{name}'")));
            }
            env.require_fresh(name, decl.pos)?;
            if name == "Int" {
                return Err(decl
                    .pos
                    .error("Int denotes the mathematical integers and cannot be a datatype"));
            }
            if name == "Real" {
                return Err(decl
                    .pos
                    .error("`Real` is a built-in sort and cannot be a datatype"));
            }
            if reserved_rank_name(name) {
                return Err(decl
                    .pos
                    .error("reserved builtin symbol requires a function rank"));
            }
            if !bare_name(name)
                || decl.sort_params.len() > Applied::MAX_ARITY
                || sorts::key(name, &decl.sort_params).is_none()
            {
                return Err(decl
                    .pos
                    .error(format!("invalid datatype name or rank '{name}'")));
            }
            parsed.push(Datatype {
                name,
                pos: decl.pos,
                params: &decl.sort_params,
                constructors,
            });
        }
        Ok(Self {
            env,
            declarations: parsed,
            members,
        })
    }

    fn validate(&self, fact_exists: &impl Fn(&str) -> bool) -> Result<(), Error> {
        let mut labels = BTreeSet::new();
        for datatype in &self.declarations {
            for ctor in datatype.constructors {
                self.validate_constructor(datatype, ctor, &mut labels, fact_exists)?;
            }
        }
        for datatype in &self.declarations {
            let mut params = BTreeSet::new();
            for param in datatype.params {
                if !bare_name(param)
                    || param == "Int"
                    || Env::reserved_numeric_name(param)
                    || self.env.known(param)
                    || self.members.contains_key(param.as_str())
                    || labels.contains(param.as_str())
                    || fact_exists(param)
                    || !params.insert(param.as_str())
                {
                    return Err(datatype
                        .pos
                        .error(format!("invalid or duplicate sort parameter `{param}`")));
                }
            }
            let mut arity = |head: &str| self.field_arity(head, &params);
            for field in datatype.constructors.iter().flat_map(|ctor| &ctor.fields) {
                if !sorts::sort_form(field, &mut arity) {
                    return Err(datatype.pos.error(format!("unknown sort `{field}`")));
                }
            }
        }
        Ok(())
    }

    fn validate_constructor(
        &self,
        datatype: &Datatype<'d>,
        ctor: &'d Constructor,
        labels: &mut BTreeSet<&'d str>,
        fact_exists: &impl Fn(&str) -> bool,
    ) -> Result<(), Error> {
        let pos = datatype.pos;
        let name = ctor.name.as_str();
        if fact_exists(name) {
            return Err(pos.error(format!("duplicate declaration '{name}'")));
        }
        if reserved_rank_name(name) {
            return Err(pos.error("reserved builtin symbol cannot be a constructor"));
        }
        self.env.require_fresh(name, pos)?;
        if self.members.contains_key(name) || !labels.insert(name) {
            return Err(pos.error(format!("duplicate constructor `{name}`")));
        }
        if !bare_name(name)
            || matches!(name, "Int" | "Real")
            || sorts::key(name, datatype.params).is_none()
        {
            return Err(pos.error(format!("invalid constructor name or rank `{name}`")));
        }
        Ok(())
    }

    fn field_arity(&self, head: &str, params: &BTreeSet<&str>) -> Option<usize> {
        if params.contains(head) {
            return Some(0);
        }
        if let Some(&index) = self.members.get(head) {
            return Some(self.declarations[index].params.len());
        }
        self.env.sort_arity(head)
    }

    fn template(&self, head: &str) -> Option<(&[Constructor], &[String])> {
        if let Some(&index) = self.members.get(head) {
            let data = self.declarations[index];
            return Some((data.constructors, data.params));
        }
        Some((
            self.env.datatypes.get(head)?,
            self.env.datatype_params.get(head)?,
        ))
    }
}

#[cfg(test)]
mod tests;
