use super::{Env, Signature, reserved_rank_name};
use crate::syntax::{Constructor, Decl, DeclKind, Error, Pos};
use std::collections::{BTreeMap, BTreeSet};

struct Datatype<'a> {
    name: &'a str,
    pos: Pos,
    constructors: &'a [Constructor],
}

impl Env {
    pub(crate) fn declare_datatypes(
        &mut self,
        declarations: &[Decl],
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<(), Error> {
        let datatypes = declarations
            .iter()
            .map(|decl| {
                let DeclKind::Data(constructors) = &decl.kind else {
                    return Err(decl.pos.error("expected a datatype declaration"));
                };
                Ok(Datatype {
                    name: &decl.name,
                    pos: decl.pos,
                    constructors,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let sorts = self.group_sorts(&datatypes, &fact_exists)?;
        self.validate_group_constructors(&datatypes, &sorts, &fact_exists)?;
        require_inhabitants(&datatypes, &sorts)?;
        for datatype in datatypes {
            self.sorts.insert(datatype.name.into());
            self.datatypes
                .insert(datatype.name.into(), datatype.constructors.to_vec());
            for constructor in datatype.constructors {
                self.signatures.insert(
                    constructor.name.clone(),
                    Signature {
                        inputs: constructor.fields.clone(),
                        output: datatype.name.into(),
                    },
                );
            }
        }
        Ok(())
    }

    fn group_sorts<'a>(
        &self,
        datatypes: &[Datatype<'a>],
        fact_exists: &impl Fn(&str) -> bool,
    ) -> Result<BTreeMap<&'a str, usize>, Error> {
        let mut sorts = BTreeMap::new();
        for (index, Datatype { name, pos, .. }) in datatypes.iter().enumerate() {
            if fact_exists(name) || sorts.insert(*name, index).is_some() {
                return Err(pos.error(format!("duplicate declaration '{name}'")));
            }
            self.require_fresh(name, *pos)?;
            if *name == "Int" {
                return Err(
                    pos.error("Int denotes the mathematical integers and cannot be a datatype")
                );
            }
            if reserved_rank_name(name) {
                return Err(pos.error("reserved builtin symbol requires a function rank"));
            }
        }
        Ok(sorts)
    }

    fn validate_group_constructors(
        &self,
        datatypes: &[Datatype<'_>],
        sorts: &BTreeMap<&str, usize>,
        fact_exists: &impl Fn(&str) -> bool,
    ) -> Result<(), Error> {
        let mut seen = BTreeSet::new();
        for Datatype {
            pos, constructors, ..
        } in datatypes
        {
            for constructor in *constructors {
                let name = constructor.name.as_str();
                if fact_exists(name) {
                    return Err(pos.error(format!("duplicate declaration '{name}'")));
                }
                if reserved_rank_name(name) {
                    return Err(pos.error("reserved builtin symbol cannot be a constructor"));
                }
                self.require_fresh(name, *pos)?;
                if sorts.contains_key(name) || !seen.insert(name) {
                    return Err(pos.error(format!("duplicate constructor `{name}`")));
                }
                for field in &constructor.fields {
                    if !sorts.contains_key(field.as_str()) {
                        self.require_sort(field, *pos)?;
                    }
                }
            }
        }
        Ok(())
    }
}

// DT-GROUP. [BarrettEtAlSMTLIB27] §4.2.3 and Definition 9. A constructor
// supplies an inhabitant once every field of a group sort is inhabited.
fn require_inhabitants(
    datatypes: &[Datatype<'_>],
    sorts: &BTreeMap<&str, usize>,
) -> Result<(), Error> {
    let mut dependent_clauses = vec![Vec::new(); datatypes.len()];
    let mut pending = Vec::new();
    let mut ready = Vec::new();
    for (index, datatype) in datatypes.iter().enumerate() {
        for constructor in datatype.constructors {
            let mut count = 0;
            for field in &constructor.fields {
                if let Some(&field_sort) = sorts.get(field.as_str()) {
                    dependent_clauses[field_sort].push(pending.len());
                    count += 1;
                }
            }
            if count == 0 {
                ready.push(index);
            }
            pending.push((index, count));
        }
    }
    let mut inhabited = vec![false; datatypes.len()];
    while let Some(sort) = ready.pop() {
        if std::mem::replace(&mut inhabited[sort], true) {
            continue;
        }
        for &clause in &dependent_clauses[sort] {
            let (result, count) = &mut pending[clause];
            *count -= 1;
            if *count == 0 {
                ready.push(*result);
            }
        }
    }
    if let Some(index) = inhabited.iter().position(|inhabited| !inhabited) {
        let Datatype { name, pos, .. } = datatypes[index];
        if datatypes.len() == 1 {
            return Err(pos.error(format!(
                "datatype `{name}` needs a constructor with no recursive fields"
            )));
        }
        return Err(pos.error(format!(
            "datatype `{name}` has no finite constructor inhabitant"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
