mod clauses;
mod facts;
mod termination;
#[cfg(test)]
mod tests;

use super::{Env, Signature};
use crate::core::{Locals, Term};
use crate::syntax::{Decl, DeclKind, Error, Param, Pos};
use std::collections::BTreeSet;

impl Env {
    pub(crate) fn declare_defs(
        &mut self,
        declarations: &[Decl],
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<Vec<Vec<(String, Term)>>, Error> {
        // DEF-GROUP. Ranks are visible while checking. Commit them only once
        // every equation, call and exported clause name has been validated.
        let mut checking = self.clone();
        checking.reserve_definitions(declarations, &fact_exists)?;
        let definitions = declarations
            .iter()
            .map(|decl| checking.check_definition(decl))
            .collect::<Result<Vec<_>, _>>()?;
        termination::validate(&definitions)?;
        let mut names = BTreeSet::new();
        let derived = definitions
            .into_iter()
            .map(|definition| checking.definition_facts(definition, &fact_exists, &mut names))
            .collect::<Result<Vec<_>, _>>()?;
        self.signatures = checking.signatures;
        Ok(derived)
    }

    fn reserve_definitions(
        &mut self,
        declarations: &[Decl],
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<(), Error> {
        for decl in declarations {
            let Decl {
                name, kind, pos, ..
            } = decl;
            let DeclKind::Def(params, output, _) = kind else {
                return Err(pos.error("expected a definition"));
            };
            self.require_fresh(name, *pos)?;
            self.validate_reserved_rank(name, kind, *pos)?;
            if fact_exists(name) {
                return Err(pos.error(format!("definition `{name}` is already declared")));
            }
            self.require_sort(output, *pos)?;
            for p in params {
                self.require_sort(&p.sort, *pos)?;
            }
            self.signatures.insert(
                name.clone(),
                Signature {
                    inputs: params.iter().map(|p| p.sort.clone()).collect(),
                    output: output.clone(),
                },
            );
        }
        Ok(())
    }

    fn check_definition<'a>(&self, decl: &'a Decl) -> Result<Definition<'a>, Error> {
        let Decl {
            name, kind, pos, ..
        } = decl;
        let DeclKind::Def(params, _, equations) = kind else {
            return Err(pos.error("expected a definition"));
        };
        if equations.is_empty() {
            return Err(pos.error(format!("definition `{name}` has no equations")));
        }
        let mut header = Locals::new();
        for param in params {
            self.bind(&mut header, &param.name, &param.sort, *pos)?;
        }
        let signature = &self.signatures[name];
        let checked = equations
            .iter()
            .map(|eq| self.validate_equation(name, signature, eq))
            .collect::<Result<Vec<_>, _>>()?;
        let measure = validate_definition_shape(name, &checked, *pos)?;
        if let Some(slot) = measure
            && self.constructors(&signature.inputs[slot]).is_none()
        {
            return Err(pos.error("a structural measure requires a datatype argument"));
        }
        Ok(Definition {
            name,
            measure,
            equations: checked,
        })
    }

    fn definition_facts(
        &self,
        definition: Definition<'_>,
        fact_exists: impl Fn(&str) -> bool,
        names: &mut BTreeSet<String>,
    ) -> Result<Vec<(String, Term)>, Error> {
        let mut derived = Vec::new();
        for equation in definition.equations {
            let pos = equation.pos;
            for (label, statement) in equation.facts(definition.name)? {
                if self.known(&label) || fact_exists(&label) || !names.insert(label.clone()) {
                    return Err(pos.error(format!("derived spec '{label}' is already declared")));
                }
                derived.push((label, statement));
            }
        }
        Ok(derived)
    }

    fn bind(&self, locals: &mut Locals, name: &str, sort: &str, pos: Pos) -> Result<(), Error> {
        if Self::reserved_numeric_name(name) {
            return Err(pos.error(format!("reserved variable name `{name}`")));
        }
        self.require_fresh(name, pos)?;
        if locals.insert(name.into(), sort.into()).is_some() {
            return Err(pos.error(format!("duplicate variable `{name}` in definition")));
        }
        Ok(())
    }
}

fn validate_definition_shape(
    name: &str,
    checked: &[CheckedEquation],
    pos: Pos,
) -> Result<Option<usize>, Error> {
    let Some(argument) = checked[0].index else {
        return if checked.len() == 1 {
            Ok(None)
        } else {
            Err(pos.error(format!(
                "definition `{name}` without a constructor pattern needs exactly one equation"
            )))
        };
    };
    let mut seen = BTreeSet::new();
    for matched in checked {
        if matched.index != Some(argument) {
            return Err(matched.pos.error(format!(
                "all equations for `{name}` must match argument {}",
                argument + 1
            )));
        }
        let constructor = matched.constructor.as_deref().expect("matched constructor");
        if !seen.insert(constructor) {
            return Err(matched.pos.error(format!(
                "duplicate equation for constructor `{constructor}`"
            )));
        }
    }
    // Uncovered tuples are unconstrained. Export only the admitted equations.
    Ok(Some(argument))
}

struct Definition<'a> {
    name: &'a str,
    measure: Option<usize>,
    equations: Vec<CheckedEquation>,
}

struct CheckedEquation {
    pos: Pos,
    index: Option<usize>,
    constructor: Option<String>,
    parameters: Vec<Param>,
    lhs: Term,
    rhs: Term,
}
