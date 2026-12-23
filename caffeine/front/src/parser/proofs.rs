use caffeine_kernel::syntax::{
    Applied, Case, DeclKind, Error, Expr, Param, Proof, ProofKind, ProofLine,
};
use std::collections::BTreeSet;

use super::{
    Kind, Parser, Token,
    datatypes::Datatype,
    edits::indent_before,
    matching::ConstructorPattern,
    offers::{SearchHistory, SharedOffers},
    spans::ScopeSpans,
};

pub(super) struct ParsedProof {
    pub proof: Proof,
    pub scope: ScopeSpans,
}

struct VariableSplit<'a> {
    start: Token<'a>,
    var: String,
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
        let prefix = self.close_lines()?;
        if prefix.lines.is_empty() && self.at(Kind::Word("induction")) {
            let start = self.bump();
            self.require_continuation(start.indent)?;
            let var = self.name("a datatype parameter")?;
            self.require_continuation(start.indent)?;
            self.expect(Kind::Symbol("{"), "`{` before constructor arms")?;
            let subject = VariableSplit { start, var };
            return self.split_proof(theorem, params, requires, anchor, prefix.search, subject);
        }
        let matched = self
            .at(Kind::Word("match"))
            .then(|| self.match_header())
            .transpose()?;
        if prefix.lines.is_empty()
            && let Some(header) = &matched
            && let Some(var) = header.bare_parameter(params)
        {
            let subject = VariableSplit {
                start: header.start,
                var: var.to_owned(),
            };
            return self.split_proof(theorem, params, requires, anchor, prefix.search, subject);
        }
        let (indent, own_line) = indent_before(self.source, anchor.start);
        let default_indent = if own_line {
            indent.to_owned()
        } else {
            format!("{indent}    ")
        };
        if matched.is_some() || matches!(self.current().kind, Kind::Word("if" | "cases")) {
            return self.guarded_proof(theorem, anchor, &default_indent, prefix, matched);
        }
        self.finish_close_proof(theorem, None, body, default_indent, None, prefix)
    }

    fn split_proof(
        &mut self,
        theorem: &str,
        params: &[Param],
        requires: &[(String, Expr)],
        anchor: Token<'_>,
        search: SearchHistory,
        subject: VariableSplit<'_>,
    ) -> Result<ParsedProof, Error> {
        let VariableSplit { start, var } = subject;
        let split = start.kind == Kind::Word("match");
        let sort = params
            .iter()
            .find(|param| param.name == var)
            .map(|param| param.sort.as_str());
        let sort = if split { None } else { sort };
        let visible = self.proof_names(theorem, params, requires);
        let inherited = search.inherit();
        let first_slot = self.document.slots.len();
        let (first, first_scope) = self.arm(theorem, sort, &visible, inherited.as_ref())?;
        let mut cases = vec![first];
        let mut arms = vec![first_scope];
        while !self.eat(Kind::Symbol("}")) {
            let (case, scope) = self.arm(theorem, sort, &visible, inherited.as_ref())?;
            cases.push(case);
            arms.push(scope);
        }
        let split_end = self.last_end();
        let close = self.split_close(first_slot)?;
        let proof = Proof {
            pos: start.pos,
            kind: if split {
                ProofKind::Match {
                    var,
                    cases,
                    close: close.is_some(),
                }
            } else {
                ProofKind::Induction {
                    var,
                    cases,
                    close: close.is_some(),
                }
            },
        };
        Ok(ParsedProof {
            proof,
            scope: ScopeSpans {
                range: anchor.start..self.current().end,
                search,
                arms,
                close,
                split_end: Some(split_end),
                ..ScopeSpans::default()
            },
        })
    }

    pub(super) fn split_close(
        &mut self,
        first_slot: usize,
    ) -> Result<Option<std::ops::Range<usize>>, Error> {
        let token = self.current();
        if !self.eat(Kind::Word("close")) {
            return Ok(None);
        }
        if !self.at(Kind::Symbol("}")) {
            return Err(self.expected("`}` after the shared bare `close`"));
        }
        // SCOPE-CLOSE covers the arms for editing. Their AST still records
        // only a close written inside that arm.
        for slot in &mut self.document.slots[first_slot..] {
            slot.complete = true;
        }
        Ok(Some(token.start..token.end))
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
            if decl.name == theorem {
                names.extend(decl.sort_params.iter().cloned());
            }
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
        inherited: Option<&SharedOffers>,
    ) -> Result<(Case, ScopeSpans), Error> {
        let ConstructorPattern {
            start,
            constructor,
            fields,
            field_spans,
        } = self.constructor_pattern()?;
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
            inherited.cloned(),
        )?;
        self.expect(Kind::Symbol("}"), "`}` after constructor arm proof")?;
        scope.range.start = start.start;
        scope.header = Some(header);
        scope.fields = field_spans;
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
            .find(|decl| decl.name == Applied::owner(sort))
            .and_then(|decl| Datatype::new(decl, sort))
            .and_then(|data| data.fields(constructor));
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
                ProofLine::Check { .. } => (),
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
}
