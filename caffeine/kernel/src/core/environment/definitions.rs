mod clauses;
mod facts;

use super::{Env, Signature};
use crate::core::{Locals, Term};
use crate::syntax::{Constructor, Equation, Error, Param, Pos};
use std::collections::BTreeSet;

impl Env {
    pub(super) fn declare_def(
        &mut self,
        name: &str,
        params: &[Param],
        output: &str,
        equations: &[Equation],
        pos: Pos,
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<Vec<(String, Term)>, Error> {
        self.require_sort(output, pos)?;
        if equations.is_empty() {
            return Err(pos.error(format!("definition `{name}` has no equations")));
        }
        let signature = self.definition_signature(name, params, output, pos)?;

        // Equations can see the new rank while checking recursive calls.
        let mut checking = self.clone();
        checking.signatures.insert(name.into(), signature.clone());
        let checked = equations
            .iter()
            .map(|eq| checking.validate_equation(name, &signature, eq))
            .collect::<Result<Vec<_>, _>>()?;
        self.validate_definition_shape(name, &signature, &checked, pos)?;
        let mut derived = Vec::new();
        let mut names = BTreeSet::new();
        for equation in checked {
            let pos = equation.pos;
            for (label, statement) in equation.facts(name)? {
                if self.known(&label) || fact_exists(&label) || !names.insert(label.clone()) {
                    return Err(pos.error(format!("derived spec '{label}' is already declared")));
                }
                derived.push((label, statement));
            }
        }
        self.signatures.insert(name.into(), signature);
        Ok(derived)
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

    fn validate_definition_shape(
        &self,
        name: &str,
        signature: &Signature,
        checked: &[CheckedEquation],
        pos: Pos,
    ) -> Result<(), Error> {
        if let Some(argument) = checked[0].index {
            let sort = &signature.inputs[argument];
            self.validate_structural_clauses(name, sort, argument, checked, pos)
        } else if checked.len() == 1 {
            Ok(())
        } else {
            Err(pos.error(format!(
                "definition `{name}` without a constructor pattern needs exactly one equation"
            )))
        }
    }

    fn validate_structural_clauses(
        &self,
        name: &str,
        sort: &str,
        argument: usize,
        checked: &[CheckedEquation],
        pos: Pos,
    ) -> Result<(), Error> {
        let constructors = self
            .constructors(sort)
            .expect("the structural argument has a datatype sort");
        let mut clauses = BTreeSet::new();
        for matched in checked {
            let Some(constructor) = matched
                .constructor
                .as_deref()
                .filter(|_| matched.index == Some(argument))
            else {
                return Err(matched.pos.error(format!(
                    "all equations for `{name}` must match argument {}",
                    argument + 1
                )));
            };
            if !clauses.insert(constructor) {
                return Err(matched.pos.error(format!(
                    "duplicate equation for constructor `{constructor}`"
                )));
            }
        }
        validate_coverage(name, constructors, &clauses, pos)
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
    clauses: &BTreeSet<&str>,
    pos: Pos,
) -> Result<(), Error> {
    for constructor in constructors {
        if !clauses.contains(constructor.name.as_str()) {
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
    parameters: Vec<Param>,
    lhs: Term,
    rhs: Term,
}
