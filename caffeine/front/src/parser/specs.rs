use caffeine_kernel::syntax::{Decl, DeclKind, Error, Expr, Pos, Proof, ProofKind};
use std::collections::{BTreeMap, BTreeSet};

use super::{Kind, Parser, defined::DefinitionGroup, snapshots};

#[derive(Default)]
struct Specs {
    names: BTreeMap<String, usize>,
    positions: Vec<usize>,
    justifications: BTreeMap<String, Justification>,
    functions: BTreeSet<usize>,
    definitions: Vec<DefinitionGroup>,
}

struct Justification {
    pos: Pos,
    kind: JustificationKind,
}

enum JustificationKind {
    Proof {
        start: usize,
        open: usize,
        end: usize,
    },
    Postulate,
    Todo,
    Defined,
}

pub(super) fn read_file(parser: &mut Parser<'_>) -> Result<(), Error> {
    let mut specs = Specs::default();
    while !parser.at(Kind::End) {
        match parser.current().kind {
            Kind::Word("spec") if parser.tokens[parser.index + 1].kind == Kind::Symbol("{") => {
                let snapshot = snapshots::read(parser)?;
                parser.document.decls.push(snapshot);
            }
            Kind::Word("spec") => specs.statement(parser, None)?,
            Kind::Word("proof" | "postulate" | "todo") => specs.justification(parser)?,
            Kind::Word("defined") => specs.definition(parser)?,
            Kind::Word(keyword @ ("theorem" | "rule" | "axiom")) => {
                let replacement = if keyword == "theorem" {
                    "proof"
                } else {
                    "postulate"
                };
                return Err(parser.pos().error(format!(
                    "`{keyword}` declarations have been removed. Write a named `spec` with a `{replacement}`"
                )));
            }
            _ => {
                if parser.at(Kind::Word("function")) {
                    specs.functions.insert(parser.document.decls.len());
                }
                let decl = parser.declaration()?;
                parser.document.decls.push(decl);
            }
        }
    }
    specs.finish(parser)?;
    parser.document.source_index.index_uses(&parser.tokens);
    parser.document.slots.sort_by_key(|slot| slot.insert);
    Ok(())
}

impl Specs {
    fn statement(&mut self, parser: &mut Parser<'_>, postulate: Option<Pos>) -> Result<(), Error> {
        let decl = parser.specification()?;
        let index = parser.document.decls.len();
        if self.names.insert(decl.name.clone(), index).is_some() {
            return Err(decl.pos.error(format!("duplicate spec `{}`", decl.name)));
        }
        if let Some(pos) = postulate {
            self.add_justification(decl.name.clone(), pos, JustificationKind::Postulate)?;
            parser.document.inline_postulates.insert(decl.name.clone());
        }
        self.positions.push(index);
        parser.document.spec_names.push(decl.name.clone());
        parser.document.decls.push(decl);
        Ok(())
    }

    fn justification(&mut self, parser: &mut Parser<'_>) -> Result<(), Error> {
        let start = parser.bump();
        parser.require_continuation(start.indent)?;
        if start.kind == Kind::Word("postulate") && parser.at(Kind::Word("spec")) {
            return self.statement(parser, Some(start.pos));
        }
        let name = parser.name("the spec being justified")?;
        if parser.at_sort_tuple(start.indent) {
            return Err(parser
                .pos()
                .error("justify a spec by its bare name to inherit its sort parameters"));
        }
        let kind = match start.kind {
            Kind::Word("proof") => {
                parser.require_continuation(start.indent)?;
                parser.defer_proof(start.start)?
            }
            Kind::Word("postulate") => JustificationKind::Postulate,
            Kind::Word("todo") => JustificationKind::Todo,
            _ => unreachable!("justification keyword checked"),
        };
        parser.statement_break(start.indent)?;
        self.add_justification(name, start.pos, kind)
    }

    fn definition(&mut self, parser: &mut Parser<'_>) -> Result<(), Error> {
        let group = DefinitionGroup::read(parser)?;
        for name in &group.clauses {
            self.add_justification(name.clone(), group.pos, JustificationKind::Defined)?;
        }
        self.definitions.push(group);
        Ok(())
    }

    fn add_justification(
        &mut self,
        name: String,
        pos: Pos,
        kind: JustificationKind,
    ) -> Result<(), Error> {
        let justification = Justification { pos, kind };
        if self
            .justifications
            .insert(name.clone(), justification)
            .is_some()
        {
            return Err(pos.error(format!("spec `{name}` already has a justification")));
        }
        Ok(())
    }

    fn finish(mut self, parser: &mut Parser<'_>) -> Result<(), Error> {
        for (name, justification) in &self.justifications {
            if !self.names.contains_key(name) {
                return Err(justification.pos.error(format!("no spec named `{name}`")));
            }
        }
        for group in self.definitions {
            let (index, kind) =
                group.lower(&parser.document.decls, &self.functions, &self.names)?;
            parser.document.decls[index].kind = kind;
        }
        let end = parser.index;
        let mut consumed = BTreeSet::new();
        for index in self.positions {
            let decl = &parser.document.decls[index];
            let justification = self.justifications.remove(&decl.name).ok_or_else(|| {
                decl.pos.error(format!(
                    "spec `{}` needs a proof, postulate or todo, or membership in a definition group",
                    decl.name
                ))
            })?;
            if matches!(justification.kind, JustificationKind::Defined) {
                consumed.insert(index);
            } else {
                parser.justify(index, justification)?;
            }
        }
        let mut index = 0;
        parser.document.decls.retain(|_| {
            let keep = !consumed.contains(&index);
            index += 1;
            keep
        });
        parser.index = end;
        Ok(())
    }
}

impl Parser<'_> {
    fn specification(&mut self) -> Result<Decl, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let name = self.declared_name("a spec name")?;
        let sort_params = self.sort_binders(start.indent)?;
        self.require_continuation(start.indent)?;
        let mut params = if self.at(Kind::Symbol("(")) {
            self.arguments(|p| p.spec_parameter(&name, p.current().indent))?
        } else {
            Vec::new()
        };
        let annotations = self.annotations(start.pos, start.indent)?;
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before the spec statement")?;
        while self.at(Kind::Word("constant")) {
            let indent = self.bump().indent;
            params.push(self.spec_parameter(&name, indent)?);
            self.statement_break(indent)?;
        }
        let mut requires = self.facts(&name)?;
        let goal = self.spec_goal(&name, &mut requires)?;
        self.record_statement(start);
        let annotations = self.spec_tail(annotations)?;
        self.add_triggers(name.clone(), &params, &annotations)?;
        self.statement_break(start.indent)?;
        Ok(Decl {
            sort_params,
            pos: start.pos,
            name,
            kind: DeclKind::Theorem {
                params,
                requires,
                goal,
                proof: Proof {
                    pos: start.pos,
                    kind: ProofKind::Todo,
                },
            },
        })
    }

    fn spec_parameter(&mut self, spec: &str, indent: usize) -> Result<super::Param, Error> {
        let token = self.current();
        let param = self.param_on(indent)?;
        self.document
            .source_index
            .add_parameter(spec, token.start..token.end);
        Ok(param)
    }

    fn spec_goal(
        &mut self,
        theorem: &str,
        requires: &mut Vec<(String, Expr)>,
    ) -> Result<Expr, Error> {
        if self.at(Kind::Word("show")) {
            let start = self.bump();
            let goal = self.expr(start.indent)?;
            self.statement_break(start.indent)?;
            let span = start.start..self.last_end();
            self.document.source_index.add_goal(theorem, span);
            return Ok(goal);
        }
        if requires.len() == 1 && requires[0].0 == "$fact.0" {
            let (label, goal) = requires.pop().expect("one statement");
            self.document.source_index.promote_goal(theorem, &label);
            return Ok(goal);
        }
        Err(self.expected("one statement or `show` after the spec premises"))
    }

    // Defer parsing, so a proof can appear before its statement and still see
    // its parameters, premises, and recursive case fields.
    fn defer_proof(&mut self, start: usize) -> Result<JustificationKind, Error> {
        let open = self.index;
        self.expect(Kind::Symbol("{"), "`{` before proof body")?;
        let mut depth = 1;
        while depth > 0 {
            match self.current().kind {
                Kind::Symbol("{") => depth += 1,
                Kind::Symbol("}") => depth -= 1,
                Kind::End => return Err(self.expected("`}` after proof body")),
                _ => {}
            }
            self.bump();
        }
        Ok(JustificationKind::Proof {
            start,
            open,
            end: self.index,
        })
    }

    fn justify(&mut self, index: usize, item: Justification) -> Result<(), Error> {
        let decl = &mut self.document.decls[index];
        let name = decl.name.clone();
        let kind = std::mem::replace(&mut decl.kind, DeclKind::Sort);
        let DeclKind::Theorem {
            params,
            requires,
            goal,
            ..
        } = kind
        else {
            unreachable!("only spec statements are pending")
        };
        let proof = match item.kind {
            JustificationKind::Postulate => {
                if requires.len() >= 256 {
                    return Err(item.pos.error("postulate has too many premises"));
                }
                let statement = requires.into_iter().rev().fold(goal, |body, (_, premise)| {
                    Expr::Imp(Box::new(premise), Box::new(body))
                });
                self.document.decls[index].kind = DeclKind::Axiom(params, statement);
                return Ok(());
            }
            JustificationKind::Todo => Proof {
                pos: item.pos,
                kind: ProofKind::Todo,
            },
            JustificationKind::Defined => unreachable!("definition members are lowered as a group"),
            JustificationKind::Proof { start, open, end } => {
                self.index = open;
                let anchor = self.bump();
                let mut parsed = self.spec_proof(&name, &params, &requires, anchor)?;
                self.expect(Kind::Symbol("}"), "`}` after proof body")?;
                if self.index != end {
                    return Err(anchor.pos.error("proof body ended outside its block"));
                }
                parsed.scope.range.start = start;
                self.document.source_index.add_proof(name, parsed.scope);
                parsed.proof
            }
        };
        self.document.decls[index].kind = DeclKind::Theorem {
            params,
            requires,
            goal,
            proof,
        };
        Ok(())
    }
}
