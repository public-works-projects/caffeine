use caffeine_kernel::syntax::{
    Case, DeclKind, Error, Expr, Param, Proof, ProofKind, ProofLine, Use,
};
use std::collections::BTreeSet;
use std::ops::Range;

use super::{
    Kind, Parser, Slot, Token,
    edits::{indent_before, line_start},
    spans::{AllowSpan, ScopeSpans},
};

struct ProofLines {
    lines: Vec<ProofLine>,
    spans: Vec<Range<usize>>,
    allows: Vec<AllowSpan>,
}

pub(super) struct ParsedProof {
    pub proof: Proof,
    pub scope: ScopeSpans,
}

impl Parser<'_> {
    pub(super) fn theorem_proof(
        &mut self,
        theorem: &str,
        params: &[Param],
        requires: &[(String, Expr)],
        anchor: Token<'_>,
    ) -> Result<ParsedProof, Error> {
        let start = self.current().start;
        if !self.at(Kind::Word("decreases")) {
            self.document
                .measure_slots
                .insert(theorem.into(), start..start);
            return self.proof_body(theorem, params, requires, anchor);
        }
        let pos = self.pos();
        let measure = self.measure(params)?;
        let end = self.tokens[self.index - 1].end;
        self.document
            .measure_slots
            .insert(theorem.into(), start..end);
        let mut parsed = self.proof_body(theorem, params, requires, anchor)?;
        parsed.proof = Proof {
            pos,
            kind: ProofKind::Measured {
                measure,
                proof: Box::new(parsed.proof),
            },
        };
        Ok(parsed)
    }

    fn proof_body(
        &mut self,
        theorem: &str,
        params: &[Param],
        requires: &[(String, Expr)],
        anchor: Token<'_>,
    ) -> Result<ParsedProof, Error> {
        let body = self.current();
        let mut allows = Vec::new();
        while self.at(Kind::Word("allow")) {
            allows.push(self.allow_line()?);
        }
        if self.at(Kind::Word("cases")) {
            let start = self.bump();
            return Err(start.pos.error(match self.current().kind {
                Kind::Word(var) => format!(
                    "Datatype splits now use `match`. Replace `cases {var}` with `match {var}`."
                ),
                _ => "`cases` is reserved for ordered statement arms, which are not available yet."
                    .into(),
            }));
        }
        if matches!(self.current().kind, Kind::Word("match" | "induction")) {
            return self.split_proof(theorem, params, requires, anchor, allows);
        }
        let (indent, own_line) = indent_before(self.source, anchor.start);
        let default_indent = if own_line {
            indent.to_owned()
        } else {
            format!("{indent}    ")
        };
        let mut parsed = self.close_proof(theorem, None, body, default_indent, &allows)?;
        allows.append(&mut parsed.scope.allows);
        parsed.scope.allows = allows;
        Ok(parsed)
    }

    fn split_proof(
        &mut self,
        theorem: &str,
        params: &[Param],
        requires: &[(String, Expr)],
        anchor: Token<'_>,
        allows: Vec<AllowSpan>,
    ) -> Result<ParsedProof, Error> {
        let start = self.bump();
        let split = start.kind == Kind::Word("match");
        self.require_continuation(start.indent)?;
        let var = self.name("a datatype parameter")?;
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before constructor arms")?;
        let sort = params
            .iter()
            .find(|param| param.name == var)
            .map(|param| param.sort.as_str());
        let sort = if split { None } else { sort };
        let visible = self.proof_names(theorem, params, requires);
        let (first, first_scope) = self.arm(theorem, sort, &visible, &allows)?;
        let mut cases = vec![first];
        let mut arms = vec![first_scope];
        while !self.eat(Kind::Symbol("}")) {
            let (case, scope) = self.arm(theorem, sort, &visible, &allows)?;
            cases.push(case);
            arms.push(scope);
        }
        let proof = Proof {
            pos: start.pos,
            kind: if split {
                ProofKind::Match { var, cases }
            } else {
                ProofKind::Induction { var, cases }
            },
        };
        Ok(ParsedProof {
            proof,
            scope: ScopeSpans {
                range: anchor.start..self.current().end,
                allows,
                arms,
                split_end: Some(self.last_end()),
                ..ScopeSpans::default()
            },
        })
    }

    fn proof_names(
        &self,
        theorem: &str,
        params: &[Param],
        requires: &[(String, Expr)],
    ) -> BTreeSet<String> {
        let mut names = BTreeSet::from([theorem.to_owned()]);
        for decl in &self.document.decls {
            names.insert(decl.name.clone());
            if let DeclKind::Data(constructors) = &decl.kind {
                names.extend(constructors.iter().map(|item| item.name.clone()));
            }
        }
        names.extend(params.iter().map(|param| param.name.clone()));
        names.extend(requires.iter().map(|(label, _)| label.clone()));
        names
    }

    fn arm(
        &mut self,
        theorem: &str,
        sort: Option<&str>,
        visible: &BTreeSet<String>,
        allows: &[AllowSpan],
    ) -> Result<(Case, ScopeSpans), Error> {
        let start = self.current();
        let constructor = self.name("a constructor name")?;
        let fields = if self.continuing(start.indent) && self.at(Kind::Symbol("(")) {
            self.arguments(|p| p.name("a field name"))?
        } else {
            Vec::new()
        };
        let hypotheses = if self.continuing(start.indent) && self.eat(Kind::Word("with")) {
            Some(self.comma_list(start.indent, |p| {
                p.require_continuation(start.indent)?;
                p.name("an induction hypothesis name")
            })?)
        } else {
            None
        };
        let header = start.start..self.last_end();
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before constructor arm proof")?;
        let (indent, _) = indent_before(self.source, start.start);
        let ParsedProof { proof, mut scope } = self.close_proof(
            theorem,
            Some(constructor.clone()),
            self.current(),
            format!("{indent}    "),
            allows,
        )?;
        self.expect(Kind::Symbol("}"), "`}` after constructor arm proof")?;
        scope.range.start = start.start;
        scope.header = Some(header);
        let hypotheses = hypotheses.unwrap_or_else(|| {
            self.default_hypotheses(sort, &constructor, visible, &fields, &proof)
        });
        Ok((
            Case {
                pos: start.pos,
                constructor,
                fields,
                hypotheses,
                proof,
            },
            scope,
        ))
    }

    fn default_hypotheses(
        &self,
        sort: Option<&str>,
        constructor: &str,
        visible: &BTreeSet<String>,
        local_fields: &[String],
        proof: &Proof,
    ) -> Vec<String> {
        let Some(sort) = sort else { return Vec::new() };
        let fields = self
            .document
            .decls
            .iter()
            .find_map(|decl| match &decl.kind {
                DeclKind::Data(constructors) if decl.name == sort => constructors
                    .iter()
                    .find(|item| item.name == constructor)
                    .map(|item| &item.fields),
                _ => None,
            });
        let count = fields.map_or(0, |fields| {
            fields.iter().filter(|field| *field == sort).count()
        });
        let ProofKind::Close { lines, .. } = &proof.kind else {
            unreachable!("an arm has a close proof")
        };
        let mut names = BTreeSet::new();
        for line in lines {
            match line {
                ProofLine::Use(item) => names.extend(&item.witnesses),
                ProofLine::Arithmetic(step) => {
                    names.insert(&step.name);
                }
            }
        }
        (1..)
            .map(|index| format!("ih{index}"))
            .filter(|name| {
                !visible.contains(name) && !local_fields.contains(name) && !names.contains(name)
            })
            .take(count)
            .collect()
    }

    pub(super) fn close_proof(
        &mut self,
        theorem: &str,
        case: Option<String>,
        start: Token<'_>,
        fallback_indent: String,
        inherited: &[AllowSpan],
    ) -> Result<ParsedProof, Error> {
        let ProofLines {
            lines,
            spans,
            allows,
        } = self.close_lines()?;
        let stop = self.current();
        let complete = self.eat(Kind::Word("close"));
        if !self.at(Kind::Symbol("}")) {
            return Err(self.expected(if complete {
                "`}` after `close`"
            } else {
                "`use`, `allow`, `arith`, `close`, or `}`"
            }));
        }
        let (stop_indent, own_line) = indent_before(self.source, stop.start);
        let (first_indent, first_own_line) = indent_before(self.source, start.start);
        let indent = if complete && own_line {
            stop_indent.to_owned()
        } else if start.start != stop.start && first_own_line {
            first_indent.to_owned()
        } else {
            fallback_indent
        };
        let insert = if own_line {
            line_start(self.source, stop.start)
        } else {
            stop.start
        };
        self.document.slots.push(Slot {
            theorem: theorem.into(),
            case,
            insert,
            indent,
            complete,
            body_start: start.start,
            body_end: if complete { stop.end } else { stop.start },
            allows: inherited
                .iter()
                .chain(&allows)
                .map(|allow| (allow.pos, allow.name.clone()))
                .collect(),
        });
        Ok(ParsedProof {
            proof: Proof {
                pos: stop.pos,
                kind: ProofKind::Close { lines, complete },
            },
            scope: ScopeSpans {
                range: start.start..self.current().end,
                allows,
                lines: spans,
                close: complete.then_some(stop.start..stop.end),
                ..ScopeSpans::default()
            },
        })
    }

    fn close_lines(&mut self) -> Result<ProofLines, Error> {
        let mut lines = Vec::new();
        let mut spans = Vec::new();
        let mut allows = Vec::new();
        loop {
            let start = self.current();
            let line = match start.kind {
                Kind::Word("allow") => {
                    allows.push(self.allow_line()?);
                    continue;
                }
                Kind::Word("arith") => ProofLine::Arithmetic(self.arithmetic_line()?),
                Kind::Word("use") => {
                    let item = self.use_line()?;
                    self.statement_break(start.indent)?;
                    ProofLine::Use(item)
                }
                _ => {
                    return Ok(ProofLines {
                        lines,
                        spans,
                        allows,
                    });
                }
            };
            lines.push(line);
            spans.push(start.start..self.last_end());
        }
    }

    fn allow_line(&mut self) -> Result<AllowSpan, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let name = self.name("a spec or definition name")?;
        self.statement_break(start.indent)?;
        Ok(AllowSpan {
            pos: start.pos,
            name,
            range: start.start..self.last_end(),
        })
    }

    fn use_line(&mut self) -> Result<Use, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let name = self.name("an instance source")?;
        let args = if self.continuing(start.indent) && self.at(Kind::Symbol("(")) {
            self.arguments(|p| p.expr(start.indent))?
        } else {
            Vec::new()
        };
        let witnesses = if self.continuing(start.indent) && self.eat(Kind::Word("with")) {
            self.comma_list(start.indent, |p| {
                p.require_continuation(start.indent)?;
                p.name("a witness name")
            })?
        } else {
            Vec::new()
        };
        Ok(Use {
            pos: start.pos,
            name,
            args,
            witnesses,
        })
    }
}
