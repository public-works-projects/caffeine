use caffeine_kernel::syntax::{Case, DeclKind, Error, Expr, Param, Proof, ProofKind, ProofLine};
use std::collections::BTreeSet;

use super::{
    Kind, Parser, Token,
    edits::indent_before,
    offers::{SearchHistory, SharedOffers},
    spans::ScopeSpans,
};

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
        let mut search = SearchHistory::default();
        while matches!(self.current().kind, Kind::Word("allow") | Kind::Symbol(".")) {
            search.push(self.search_line()?);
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
            return self.split_proof(theorem, params, requires, anchor, search);
        }
        let (indent, own_line) = indent_before(self.source, anchor.start);
        let default_indent = if own_line {
            indent.to_owned()
        } else {
            format!("{indent}    ")
        };
        let mut parsed = self.close_proof(theorem, None, body, default_indent, search.inherit())?;
        search.append(parsed.scope.search);
        parsed.scope.search = search;
        Ok(parsed)
    }

    fn split_proof(
        &mut self,
        theorem: &str,
        params: &[Param],
        requires: &[(String, Expr)],
        anchor: Token<'_>,
        search: SearchHistory,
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

    fn split_close(&mut self, first_slot: usize) -> Result<Option<std::ops::Range<usize>>, Error> {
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
            inherited.cloned(),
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
