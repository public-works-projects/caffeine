//! Match explicit equation specs to the facts ordinary definition admission generates.
use caffeine_kernel::syntax::{Applied, Decl, DeclKind, Equation, Error, Expr, Param, Pos};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

use super::{Kind, Parser, datatypes::Datatype};

pub(super) struct DefinitionGroup {
    pub(super) pos: Pos,
    pub(super) clauses: Vec<String>,
    name: String,
    before: usize,
}

impl DefinitionGroup {
    pub(super) fn read(parser: &mut Parser<'_>) -> Result<Self, Error> {
        let start = parser.bump();
        parser.require_continuation(start.indent)?;
        let name = parser.name("the function being defined")?;
        if parser.at_sort_tuple(start.indent) {
            return Err(parser
                .pos()
                .error("`defined` cannot bind or apply sort parameters"));
        }
        parser.require_continuation(start.indent)?;
        parser.expect(Kind::Word("by"), "`by` before the defining specs")?;
        let clauses = parser.comma_list(start.indent, |p| {
            p.require_continuation(start.indent)?;
            let name = p.name("a defining spec name")?;
            if p.at_sort_tuple(start.indent) {
                return Err(p.pos().error("a defining spec cannot have sort arguments"));
            }
            Ok(name)
        })?;
        parser.statement_break(start.indent)?;
        Ok(Self {
            pos: start.pos,
            clauses,
            name,
            before: parser.document.decls.len(),
        })
    }

    pub(super) fn lower(
        &self,
        declarations: &[Decl],
        functions: &BTreeSet<usize>,
        specs: &BTreeMap<String, usize>,
    ) -> Result<(usize, DeclKind), Error> {
        let (index, rank) = self.rank(declarations, functions)?;
        if !rank.sort_params.is_empty() {
            return Err(self
                .pos
                .error("`defined` requires a function without sort parameters"));
        }
        let DeclKind::Function(inputs, output) = &rank.kind else {
            return Err(self
                .pos
                .error(format!("`{}` already has a definition group", self.name)));
        };
        let shapes = Shapes::new(&declarations[..index]);
        let mut equations = Vec::new();
        let mut position = None;
        for label in &self.clauses {
            let spec = specs[label];
            let decl = &declarations[spec];
            if !decl.sort_params.is_empty() {
                return Err(decl
                    .pos
                    .error("a defining spec cannot bind sort parameters"));
            }
            if spec <= index {
                return Err(decl.pos.error(format!(
                    "declare function `{}` before spec `{label}`",
                    self.name
                )));
            }
            let (equation, structural) = shapes.equation(&self.name, inputs, output, decl)?;
            if !equations.is_empty() && position != structural {
                return Err(decl
                    .pos
                    .error("all defining specs must match the same argument position"));
            }
            position = structural;
            equations.push(equation);
        }
        let params = inputs
            .iter()
            .enumerate()
            .map(|(index, sort)| Param {
                name: format!("$definition.{index}"),
                sort: sort.clone(),
            })
            .collect();
        Ok((index, DeclKind::Def(params, output.clone(), equations)))
    }

    fn rank<'a>(
        &self,
        declarations: &'a [Decl],
        functions: &BTreeSet<usize>,
    ) -> Result<(usize, &'a Decl), Error> {
        let mut ranks = declarations
            .iter()
            .enumerate()
            .filter(|(_, decl)| decl.name == self.name);
        let Some((index, decl)) = ranks
            .next()
            .filter(|(index, _)| *index < self.before && functions.contains(index))
        else {
            return Err(self.pos.error(format!(
                "defined `{}` needs an earlier function declaration",
                self.name
            )));
        };
        if ranks.next().is_some()
            || declarations.iter().any(|d| matches!(&d.kind, DeclKind::Data(ctors) if ctors.iter().any(|c| c.name == self.name)))
        {
            return Err(self.pos.error(format!("function name `{}` is already declared", self.name)));
        }
        Ok((index, decl))
    }
}

struct Shapes<'a> {
    datatypes: BTreeMap<&'a str, &'a Decl>,
}

struct Pattern {
    params: Vec<Param>,
    constructor: Option<(usize, String)>,
}

impl<'a> Shapes<'a> {
    fn new(prefix: &'a [Decl]) -> Self {
        let datatypes = prefix
            .iter()
            .filter(|decl| matches!(&decl.kind, DeclKind::Data(_)))
            .map(|decl| (decl.name.as_str(), decl))
            .collect();
        Self { datatypes }
    }

    fn equation(
        &self,
        name: &str,
        inputs: &[String],
        output: &str,
        clause: &Decl,
    ) -> Result<(Equation, Option<usize>), Error> {
        let pos = clause.pos;
        let DeclKind::Theorem {
            params,
            requires,
            goal: Expr::Eq(lhs, rhs),
            ..
        } = &clause.kind
        else {
            return Err(pos.error("a defining spec must be an equality"));
        };
        if !requires.is_empty() {
            return Err(pos.error("a defining spec cannot have premises"));
        }
        if output == "Bool" && quantified(rhs) {
            return Err(pos.error(
                "a quantified Boolean definition generates direction specs, not one equality spec",
            ));
        }
        let args = application(lhs)
            .filter(|(head, args)| *head == name && args.len() == inputs.len())
            .map(|(_, args)| args)
            .ok_or_else(|| {
                pos.error(format!(
                    "a defining equality must apply `{name}` to {} arguments on the left",
                    inputs.len()
                ))
            })?;
        let pattern = self.pattern(args, inputs, pos)?;
        if *params != pattern.params {
            return Err(pos.error(
                "defining spec binders must match left-hand pattern names and sorts in order",
            ));
        }
        let (index, suffix) = pattern
            .constructor
            .map_or((None, "eq".to_owned()), |(index, name)| (Some(index), name));
        let canonical = format!("{name}_{suffix}");
        if clause.name != canonical {
            return Err(pos.error(format!(
                "this equation must use the canonical spec name `{canonical}`"
            )));
        }
        Ok((
            Equation {
                pos,
                lhs: *lhs.clone(),
                rhs: *rhs.clone(),
            },
            index,
        ))
    }

    fn pattern(&self, args: &[Expr], inputs: &[String], pos: Pos) -> Result<Pattern, Error> {
        let mut params = Vec::new();
        let mut constructor = None;
        for (index, (arg, sort)) in args.iter().zip(inputs).enumerate() {
            if let Some((head, fields)) = application(arg)
                && let Some(sorts) = self.constructor_fields(head, sort)
            {
                let base = Applied::owner(head);
                if constructor.replace((index, base.to_owned())).is_some() {
                    return Err(
                        pos.error("a defining spec may match only one constructor argument")
                    );
                }
                if fields.len() != sorts.len() {
                    return Err(pos.error(format!(
                        "constructor `{head}` expects {} fields",
                        sorts.len()
                    )));
                }
                for (field, sort) in fields.iter().zip(sorts.iter()) {
                    params.push(pattern_variable(field, sort, pos)?);
                }
            } else {
                params.push(pattern_variable(arg, sort, pos)?);
            }
        }
        let names: BTreeSet<_> = params.iter().map(|param| &param.name).collect();
        if names.len() != params.len() {
            return Err(pos.error("a defining pattern must bind each variable once"));
        }
        Ok(Pattern {
            params,
            constructor,
        })
    }

    fn constructor_fields<'b>(&'b self, head: &str, sort: &'b str) -> Option<Cow<'b, [String]>> {
        Datatype::new(self.datatypes.get(Applied::owner(sort))?, sort)?.term_fields(head)
    }
}

fn application(expr: &Expr) -> Option<(&str, &[Expr])> {
    match expr {
        Expr::App(name, args) => Some((name, args)),
        Expr::Name(name) => Some((name, &[])),
        _ => None,
    }
}

fn pattern_variable(expr: &Expr, sort: &str, pos: Pos) -> Result<Param, Error> {
    let Expr::Name(name) = expr else {
        return Err(pos.error(
            "a defining pattern needs a variable or a flat constructor of the argument sort",
        ));
    };
    if name.contains('[') {
        return Err(
            pos.error("a defining pattern must use a constructor of the exact argument sort")
        );
    }
    Ok(Param {
        name: name.clone(),
        sort: sort.into(),
    })
}

fn quantified(expr: &Expr) -> bool {
    match expr {
        Expr::Forall(..) => true,
        Expr::App(_, args) => args.iter().any(quantified),
        Expr::Eq(a, b) | Expr::Or(a, b) | Expr::Imp(a, b) => quantified(a) || quantified(b),
        _ => false,
    }
}
