use caffeine_kernel::syntax::{Error, Expr, Param, Pos};

use super::{Kind, Parser, QuantifierAnnotations, expressions::ParsedExpr};

struct LocalSpec {
    name: String,
    params: Vec<Param>,
    body: ParsedExpr,
    annotations: QuantifierAnnotations,
}

impl Parser<'_> {
    fn local_spec(&mut self, pos: Pos, indent: usize) -> Result<LocalSpec, Error> {
        self.bump();
        self.require_continuation(indent)?;
        self.check_ordering_declaration()?;
        let name = self.name("a local spec name")?;
        self.require_continuation(indent)?;
        let params = self.arguments(Self::param)?;
        let annotations = self.annotations(pos, indent)?;
        self.require_continuation(indent)?;
        self.expect(Kind::Symbol("{"), "`{` before local spec body")?;
        let body_indent = self.current().indent;
        let body = self.statement_expr(body_indent)?;
        self.statement_break(body_indent)?;
        let annotations = self.spec_tail(annotations)?;
        Ok(LocalSpec {
            name,
            params,
            body,
            annotations,
        })
    }

    pub(super) fn spec_tail(
        &mut self,
        mut annotations: QuantifierAnnotations,
    ) -> Result<QuantifierAnnotations, Error> {
        while let Kind::Word(keyword @ ("trigger" | "no_pattern")) = self.current().kind {
            let indent = self.bump().indent;
            if keyword == "trigger" {
                annotations.triggers.push(self.trigger_terms(indent)?);
            } else {
                annotations.no_patterns.push(self.expr(indent)?);
            }
            self.statement_break(indent)?;
        }
        self.expect(Kind::Symbol("}"), "`}` after spec body")?;
        Ok(annotations)
    }

    fn trigger_terms(&mut self, indent: usize) -> Result<Vec<Expr>, Error> {
        self.require_continuation(indent)?;
        if self.at(Kind::Symbol("(")) && self.tokens[self.index + 1].kind == Kind::Symbol(")") {
            self.bump();
            self.bump();
            Ok(Vec::new())
        } else {
            self.comma_list(indent, |p| p.expr(indent))
        }
    }

    pub(super) fn add_triggers(
        &mut self,
        key: String,
        params: &[Param],
        annotations: &QuantifierAnnotations,
    ) -> Result<(), Error> {
        if annotations.has_values() {
            self.document.annotations.push(annotations.clone());
        }
        if !annotations.triggers.is_empty() {
            if self
                .document
                .triggers
                .insert(key.clone(), annotations.triggers.clone())
                .is_some()
            {
                return Err(annotations.pos.error("duplicate trigger scope"));
            }
            self.document.trigger_binders.insert(key, params.to_vec());
        }
        Ok(())
    }

    pub(super) fn facts(&mut self, theorem: &str) -> Result<Vec<(String, Expr)>, Error> {
        let mut facts = Vec::new();
        while !matches!(
            self.current().kind,
            Kind::Word("show" | "trigger" | "no_pattern") | Kind::Symbol("}") | Kind::End
        ) {
            self.fact(theorem, &mut facts)?;
        }
        Ok(facts)
    }

    fn fact(&mut self, theorem: &str, facts: &mut Vec<(String, Expr)>) -> Result<(), Error> {
        let start = self.current();
        let label = self.fact_label()?;
        match self.current().kind {
            Kind::Word("spec") => {
                if label.is_some() {
                    return Err(start
                        .pos
                        .error("a local `spec` supplies its own fact label"));
                }
                let spec = self.local_spec(start.pos, start.indent)?;
                self.add_triggers(
                    format!("{theorem}/{}", spec.name),
                    &spec.params,
                    &spec.annotations,
                )?;
                let formula = spec.body.quantify(spec.params, false, start.pos)?.expr;
                facts.push((spec.name, formula));
            }
            Kind::Word("rule") => {
                return Err(self
                    .pos()
                    .error("local `rule` has been removed. Write a named local `spec`"));
            }
            _ => {
                let formula = self.fact_expr(start.indent, label.is_some())?;
                push_fact(facts, label, formula.expr);
            }
        }
        self.statement_break(start.indent)?;
        let label = &facts.last().expect("a parsed fact").0;
        let span = start.start..self.last_end();
        self.document.source_index.add_premise(theorem, label, span);
        Ok(())
    }

    fn fact_label(&mut self) -> Result<Option<String>, Error> {
        if matches!(self.current().kind, Kind::Word(_))
            && self.tokens.get(self.index + 1).is_some_and(|next| {
                next.kind == Kind::Symbol(":") && next.pos.line == self.pos().line
            })
        {
            let name = self.name("a fact label")?;
            self.bump();
            Ok(Some(name))
        } else {
            Ok(None)
        }
    }

    fn fact_expr(&mut self, indent: usize, after_label: bool) -> Result<ParsedExpr, Error> {
        if after_label {
            self.parsed_expr(indent)
        } else {
            self.statement_expr(indent)
        }
    }
}

fn push_fact(facts: &mut Vec<(String, Expr)>, label: Option<String>, formula: Expr) {
    let label = label.unwrap_or_else(|| format!("$fact.{}", facts.len()));
    facts.push((label, formula));
}

impl QuantifierAnnotations {
    pub(super) fn has_values(&self) -> bool {
        self.qid.is_some()
            || self.skid.is_some()
            || self.weight.is_some()
            || !self.triggers.is_empty()
            || !self.no_patterns.is_empty()
    }
}

impl Parser<'_> {
    pub(super) fn annotations(
        &mut self,
        pos: Pos,
        indent: usize,
    ) -> Result<QuantifierAnnotations, Error> {
        let mut metadata = QuantifierAnnotations {
            pos,
            qid: None,
            skid: None,
            weight: None,
            triggers: Vec::new(),
            no_patterns: Vec::new(),
        };
        while self.continuing(indent) && self.eat(Kind::Symbol("@")) {
            self.annotation(indent, &mut metadata)?;
        }
        Ok(metadata)
    }

    fn annotation(
        &mut self,
        indent: usize,
        metadata: &mut QuantifierAnnotations,
    ) -> Result<(), Error> {
        let token = self.current();
        match token.kind {
            Kind::Word("qid" | "skid" | "weight" | "trigger" | "no_pattern") => {
                self.bump();
            }
            _ => return Err(self.expected("a quantifier annotation name")),
        }
        match token.kind {
            Kind::Word("qid") if metadata.qid.is_none() => {
                metadata.qid = Some(self.annotation_atom()?)
            }
            Kind::Word("skid") if metadata.skid.is_none() => {
                metadata.skid = Some(self.annotation_atom()?)
            }
            Kind::Word("weight") if metadata.weight.is_none() => {
                let atom = self.annotation_atom()?;
                metadata.weight = Some(
                    atom.parse()
                        .map_err(|_| token.pos.error("invalid quantifier weight"))?,
                );
            }
            Kind::Word("trigger") => {
                metadata.triggers.push(self.arguments(|p| p.expr(indent))?);
            }
            Kind::Word("no_pattern") => {
                metadata
                    .no_patterns
                    .push(self.parenthesized(|p| p.expr(indent))?);
            }
            _ => return Err(token.pos.error("duplicate quantifier annotation")),
        }
        Ok(())
    }

    fn annotation_atom(&mut self) -> Result<String, Error> {
        self.parenthesized(|p| match p.current().kind {
            Kind::Word(atom) | Kind::Number(atom) | Kind::AttributeValue(atom) => {
                p.bump();
                Ok(atom.into())
            }
            Kind::Symbol("-") => {
                let minus = p.bump();
                let number = p.current();
                match number.kind {
                    Kind::Number(digits) if minus.end == number.start => {
                        p.bump();
                        Ok(format!("-{digits}"))
                    }
                    _ => Err(p.expected("digits after `-` in a quantifier annotation value")),
                }
            }
            _ => Err(p.expected("a quantifier annotation value")),
        })
    }
}
