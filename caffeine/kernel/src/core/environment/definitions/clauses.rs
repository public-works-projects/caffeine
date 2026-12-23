use super::{CheckedEquation, Env, Signature};
use crate::core::{Locals, expect_sort};
use crate::syntax::{Constructor, Equation, Error, Expr, Param, Pos};

struct MatchedConstructor {
    index: usize,
    name: String,
}

struct EquationPattern {
    parameters: Vec<Param>,
    locals: Locals,
    matched: Option<MatchedConstructor>,
}

impl Env {
    pub(super) fn validate_equation(
        &self,
        name: &str,
        signature: &Signature,
        equation: &Equation,
    ) -> Result<CheckedEquation, Error> {
        let pos = equation.pos;
        let actual = equation_arguments(name, signature, equation)?;
        let EquationPattern {
            parameters,
            locals,
            matched,
        } = self.equation_pattern(actual, &signature.inputs, pos)?;
        let rhs = self.lower(&equation.rhs, &locals, pos)?;
        expect_sort(&rhs, &signature.output, pos)?;
        let lhs = self.lower(&equation.lhs, &locals, pos)?;
        let index = matched.as_ref().map(|ctor| ctor.index);
        let constructor = matched.map(|ctor| ctor.name);
        Ok(CheckedEquation {
            pos,
            index,
            constructor,
            parameters,
            lhs,
            rhs,
        })
    }

    fn equation_pattern(
        &self,
        actual: &[Expr],
        sorts: &[String],
        pos: Pos,
    ) -> Result<EquationPattern, Error> {
        let mut locals = Locals::new();
        let mut parameters = Vec::new();
        let mut matched = None;
        for (index, (expr, sort)) in actual.iter().zip(sorts).enumerate() {
            if let Some((ctor, fields)) = self.constructor_pattern(expr, sort, pos)? {
                if matched.is_some() {
                    return Err(pos.error("equations may match only one constructor argument"));
                }
                let fields = self.constructor_fields(&ctor, fields, &mut locals, pos)?;
                matched = Some(MatchedConstructor {
                    index,
                    name: ctor.name,
                });
                parameters.extend(fields);
            } else {
                let Expr::Name(local) = expr else {
                    unreachable!("an applied left-hand argument was checked as a constructor");
                };
                self.bind(&mut locals, local, sort, pos)?;
                parameters.push(Param {
                    name: local.clone(),
                    sort: sort.clone(),
                });
            }
        }
        Ok(EquationPattern {
            parameters,
            locals,
            matched,
        })
    }

    fn constructor_pattern<'a>(
        &self,
        expr: &'a Expr,
        sort: &str,
        pos: Pos,
    ) -> Result<Option<(Constructor, &'a [Expr])>, Error> {
        let constructors = self.constructors(sort);
        if constructors.is_none() && self.is_datatype(sort) {
            return Err(pos.error("constructor specialization exceeds the replay budget"));
        }
        let constructors = constructors.as_deref().unwrap_or_default();
        let lookup = |name: &str| constructors.iter().find(|item| item.name == name).cloned();
        match expr {
            Expr::App(name, fields) => {
                let ctor = lookup(name).ok_or_else(|| {
                    pos.error(format!("`{name}` is not a constructor of `{sort}`"))
                })?;
                Ok(Some((ctor, fields)))
            }
            Expr::Name(name) => Ok(lookup(name).map(|ctor| (ctor, &[][..]))),
            _ => Err(pos.error("equations match variables and constructor patterns")),
        }
    }

    fn constructor_fields(
        &self,
        ctor: &Constructor,
        fields: &[Expr],
        locals: &mut Locals,
        pos: Pos,
    ) -> Result<Vec<Param>, Error> {
        if fields.len() != ctor.fields.len() {
            return Err(pos.error(format!(
                "constructor `{}` expects {} fields, got {}",
                ctor.name,
                ctor.fields.len(),
                fields.len()
            )));
        }
        let mut parameters = Vec::new();
        for (field, field_sort) in fields.iter().zip(&ctor.fields) {
            let Expr::Name(field) = field else {
                return Err(pos.error("constructor patterns require named fields"));
            };
            self.bind(locals, field, field_sort, pos)?;
            parameters.push(Param {
                name: field.clone(),
                sort: field_sort.clone(),
            });
        }
        Ok(parameters)
    }
}

fn equation_arguments<'a>(
    name: &str,
    signature: &Signature,
    equation: &'a Equation,
) -> Result<&'a [Expr], Error> {
    let pos = equation.pos;
    let actual = match &equation.lhs {
        Expr::App(head, args) if head == name => args.as_slice(),
        Expr::Name(head) if head == name => &[],
        _ => return Err(pos.error(format!("equation must define `{name}`"))),
    };
    if actual.len() != signature.inputs.len() {
        return Err(pos.error(format!(
            "equation for `{name}` expects {} arguments, got {}",
            signature.inputs.len(),
            actual.len()
        )));
    }
    Ok(actual)
}
