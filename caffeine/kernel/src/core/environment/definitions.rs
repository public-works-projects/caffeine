mod clauses;

use super::{Clause, Definition, Env, Signature};
use crate::core::Locals;
use crate::syntax::{Constructor, Equation, Error, Param, Pos};
use std::collections::BTreeMap;

impl Env {
    pub(super) fn declare_def(
        &mut self,
        name: &str,
        params: &[Param],
        output: &str,
        equations: &[Equation],
        pos: Pos,
    ) -> Result<(), Error> {
        self.require_sort(output, pos)?;
        if equations.is_empty() {
            return Err(pos.error(format!("definition `{name}` has no equations")));
        }
        let signature = self.definition_signature(name, params, output, pos)?;

        // During elaboration the definition is visible by type, but only a
        // successfully verified definition can later participate in normalization.
        let mut checking = self.clone();
        checking.signatures.insert(name.into(), signature.clone());
        let checked = equations
            .iter()
            .map(|eq| checking.validate_equation(name, &signature, eq))
            .collect::<Result<Vec<_>, _>>()?;
        let body = self.definition_body(name, &signature, checked, pos)?;
        self.signatures.insert(name.into(), signature);
        self.definitions.insert(name.into(), body);
        Ok(())
    }

    fn definition_signature(
        &self,
        name: &str,
        params: &[Param],
        output: &str,
        pos: Pos,
    ) -> Result<Signature, Error> {
        let signature = Signature {
            inputs: params.iter().map(|param| param.sort.clone()).collect(),
            output: output.into(),
        };
        let mut header = Locals::new();
        for param in params {
            if param.name == name {
                return Err(pos.error(format!("parameter `{name}` shadows the definition")));
            }
            self.require_sort(&param.sort, pos)?;
            self.bind(&mut header, &param.name, &param.sort, pos)?;
        }
        Ok(signature)
    }

    fn definition_body(
        &self,
        name: &str,
        signature: &Signature,
        checked: Vec<CheckedEquation>,
        pos: Pos,
    ) -> Result<Definition, Error> {
        if let Some(argument) = checked[0].index {
            let sort = &signature.inputs[argument];
            self.structural_definition(name, sort, argument, checked, pos)
        } else if checked.len() == 1 {
            Ok(Definition::Plain(
                checked.into_iter().next().expect("nonempty").clause,
            ))
        } else {
            Err(pos.error(format!(
                "definition `{name}` without a constructor pattern needs exactly one equation"
            )))
        }
    }

    fn structural_definition(
        &self,
        name: &str,
        sort: &str,
        argument: usize,
        checked: Vec<CheckedEquation>,
        pos: Pos,
    ) -> Result<Definition, Error> {
        let constructors = self
            .constructors(sort)
            .expect("the structural argument has a datatype sort");
        let mut clauses = BTreeMap::new();
        for matched in checked {
            let Some(constructor) = matched
                .constructor
                .filter(|_| matched.index == Some(argument))
            else {
                return Err(matched.pos.error(format!(
                    "all equations for `{name}` must match argument {}",
                    argument + 1
                )));
            };
            if clauses
                .insert(constructor.clone(), matched.clause)
                .is_some()
            {
                return Err(matched.pos.error(format!(
                    "duplicate equation for constructor `{constructor}`"
                )));
            }
        }
        validate_coverage(name, constructors, &clauses, pos)?;
        Ok(Definition::Structural { argument, clauses })
    }

    fn bind(&self, locals: &mut Locals, name: &str, sort: &str, pos: Pos) -> Result<(), Error> {
        self.require_fresh(name, pos)?;
        if locals.insert(name.into(), sort.into()).is_some() {
            return Err(pos.error(format!("duplicate variable `{name}` in definition")));
        }
        Ok(())
    }
}

fn validate_coverage(
    name: &str,
    constructors: &[Constructor],
    clauses: &BTreeMap<String, Clause>,
    pos: Pos,
) -> Result<(), Error> {
    for constructor in constructors {
        if !clauses.contains_key(&constructor.name) {
            return Err(pos.error(format!(
                "definition `{name}` is missing a case for `{}`",
                constructor.name
            )));
        }
    }
    Ok(())
}

struct CheckedEquation {
    pos: Pos,
    index: Option<usize>,
    constructor: Option<String>,
    clause: Clause,
}
