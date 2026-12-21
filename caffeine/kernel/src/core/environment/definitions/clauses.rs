use super::{CheckedEquation, Clause, Env, Signature};
use crate::core::environment::Pattern;
use crate::core::{Kind, Locals, Term, expect_sort};
use crate::syntax::{Constructor, Equation, Error, Expr, Pos};
use std::collections::BTreeSet;

struct MatchedConstructor<'a> {
    index: usize,
    name: String,
    children: BTreeSet<&'a str>,
}

struct EquationPattern<'a> {
    arguments: Vec<Pattern>,
    locals: Locals,
    matched: Option<MatchedConstructor<'a>>,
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
            arguments,
            locals,
            matched,
        } = self.equation_pattern(actual, &signature.inputs, pos)?;
        let rhs = self.lower(&equation.rhs, &locals, pos)?;
        expect_sort(&rhs, &signature.output, pos)?;
        rhs.check_recursion(name, matched.as_ref(), &arguments, pos)?;
        let index = matched.as_ref().map(|ctor| ctor.index);
        let constructor = matched.map(|ctor| ctor.name);
        Ok(CheckedEquation {
            pos,
            index,
            constructor,
            clause: Clause { arguments, rhs },
        })
    }

    fn equation_pattern<'a>(
        &self,
        actual: &'a [Expr],
        sorts: &[String],
        pos: Pos,
    ) -> Result<EquationPattern<'a>, Error> {
        let mut locals = Locals::new();
        let mut arguments = Vec::new();
        let mut matched = None;
        for (index, (expr, sort)) in actual.iter().zip(sorts).enumerate() {
            if let Some((ctor, fields)) = self.constructor_pattern(expr, sort, pos)? {
                if matched.is_some() {
                    return Err(pos.error("equations may match only one constructor argument"));
                }
                let (fields, children) =
                    self.constructor_fields(ctor, fields, sort, &mut locals, pos)?;
                matched = Some(MatchedConstructor {
                    index,
                    name: ctor.name.clone(),
                    children,
                });
                arguments.push(Pattern::Constructor {
                    name: ctor.name.clone(),
                    fields,
                });
            } else {
                let Expr::Name(local) = expr else {
                    unreachable!("an applied left-hand argument was checked as a constructor");
                };
                self.bind(&mut locals, local, sort, pos)?;
                arguments.push(Pattern::Variable(local.clone()));
            }
        }
        Ok(EquationPattern {
            arguments,
            locals,
            matched,
        })
    }

    fn constructor_pattern<'a>(
        &self,
        expr: &'a Expr,
        sort: &str,
        pos: Pos,
    ) -> Result<Option<(&Constructor, &'a [Expr])>, Error> {
        let constructors = self.constructors(sort).unwrap_or(&[]);
        let lookup = |name: &str| constructors.iter().find(|item| item.name == name);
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

    fn constructor_fields<'a>(
        &self,
        ctor: &Constructor,
        fields: &'a [Expr],
        sort: &str,
        locals: &mut Locals,
        pos: Pos,
    ) -> Result<(Vec<String>, BTreeSet<&'a str>), Error> {
        if fields.len() != ctor.fields.len() {
            return Err(pos.error(format!(
                "constructor `{}` expects {} fields, got {}",
                ctor.name,
                ctor.fields.len(),
                fields.len()
            )));
        }
        let mut names = Vec::new();
        let mut children = BTreeSet::new();
        for (field, field_sort) in fields.iter().zip(&ctor.fields) {
            let Expr::Name(field) = field else {
                return Err(pos.error("constructor patterns require named fields"));
            };
            self.bind(locals, field, field_sort, pos)?;
            if field_sort == sort {
                children.insert(field.as_str());
            }
            names.push(field.clone());
        }
        Ok((names, children))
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

impl Term {
    fn check_recursion(
        &self,
        definition: &str,
        matched: Option<&MatchedConstructor<'_>>,
        patterns: &[Pattern],
        pos: Pos,
    ) -> Result<(), Error> {
        match self.kind() {
            Kind::App(name, args) => {
                if name == definition {
                    let ctor = matched.ok_or_else(|| {
                        pos.error(format!(
                            "recursive definition `{name}` must match on a datatype argument"
                        ))
                    })?;
                    ctor.check_call(name, args, patterns, pos)?;
                }
                for arg in args {
                    arg.check_recursion(definition, matched, patterns, pos)?;
                }
            }
            Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
                a.check_recursion(definition, matched, patterns, pos)?;
                b.check_recursion(definition, matched, patterns, pos)?;
            }
            Kind::Forall(_, body) => body.check_recursion(definition, matched, patterns, pos)?,
            _ => (),
        }
        Ok(())
    }
}

impl MatchedConstructor<'_> {
    fn check_call(
        &self,
        name: &str,
        args: &[Term],
        patterns: &[Pattern],
        pos: Pos,
    ) -> Result<(), Error> {
        if !args[self.index]
            .local_name()
            .is_some_and(|child| self.children.contains(child))
        {
            return Err(pos.error(format!(
                "recursive call of `{name}` must use an immediate recursive child"
            )));
        }
        for (index, (arg, pattern)) in args.iter().zip(patterns).enumerate() {
            if let Pattern::Variable(unchanged) = pattern
                && arg.local_name() != Some(unchanged)
            {
                return Err(pos.error(format!(
                    "recursive call of `{name}` changes nonstructural argument {}",
                    index + 1
                )));
            }
        }
        Ok(())
    }
}
