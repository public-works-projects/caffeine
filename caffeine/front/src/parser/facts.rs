use caffeine_kernel::syntax::{Error, Expr, Param, Pos};

use super::{Kind, Parser, QuantifierAnnotations, expressions::ParsedExpr};

pub(super) struct Rule {
    pub(super) params: Vec<Param>,
    pub(super) body: ParsedExpr,
    annotations: QuantifierAnnotations,
}

impl Parser<'_> {
    pub(super) fn rule_body(&mut self, pos: Pos, indent: usize) -> Result<Rule, Error> {
        self.require_continuation(indent)?;
        let params = self.arguments(Self::param)?;
        let mut annotations = self.annotations(pos, indent)?;
        self.require_continuation(indent)?;
        self.expect(Kind::Symbol("{"), "`{` before rule body")?;
        let body_indent = self.current().indent;
        let body = self.clause(body_indent, false)?;
        self.statement_break(body_indent)?;
        while let Kind::Word(keyword @ ("trigger" | "no_pattern")) = self.current().kind {
            let indent = self.bump().indent;
            if keyword == "trigger" {
                annotations.triggers.push(self.trigger_terms(indent)?);
            } else {
                annotations.no_patterns.push(self.expr(indent)?);
            }
            self.statement_break(indent)?;
        }
        self.expect(Kind::Symbol("}"), "`}` after rule body")?;
        Ok(Rule {
            params,
            body,
            annotations,
        })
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

    pub(super) fn add_triggers(&mut self, key: String, rule: &Rule) -> Result<(), Error> {
        let annotations = &rule.annotations;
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
            self.document
                .trigger_binders
                .insert(key, rule.params.clone());
        }
        Ok(())
    }

    pub(super) fn facts(&mut self, theorem: &str) -> Result<Vec<(String, Expr)>, Error> {
        let mut facts = Vec::new();
        while !matches!(
            self.current().kind,
            Kind::Word("show") | Kind::Symbol("}") | Kind::End
        ) {
            self.fact(theorem, &mut facts)?;
        }
        Ok(facts)
    }

    fn fact(&mut self, theorem: &str, facts: &mut Vec<(String, Expr)>) -> Result<(), Error> {
        let start = self.current();
        let label = self.fact_label()?;
        match self.current().kind {
            Kind::Word("rule") => {
                let pos = self.bump().pos;
                self.require_continuation(start.indent)?;
                let name = self.name("a local rule name")?;
                let rule = self.rule_body(pos, start.indent)?;
                let label = label.unwrap_or(name);
                self.add_triggers(format!("{theorem}/{label}"), &rule)?;
                let formula = rule.body.quantify(rule.params, false, pos)?.expr;
                facts.push((label, formula));
            }
            Kind::Word("if" | "unless") if label.is_none() => {
                self.conditional_fact(start.indent, facts)?;
            }
            _ => {
                let formula = self.clause(start.indent, label.is_some())?;
                push_fact(facts, label, formula.expr);
            }
        }
        self.statement_break(start.indent)
    }

    fn conditional_fact(
        &mut self,
        indent: usize,
        facts: &mut Vec<(String, Expr)>,
    ) -> Result<(), Error> {
        let unless = self.bump().kind == Kind::Word("unless");
        let guard = self.parsed_expr(indent)?;
        if self.continuing(indent) && self.eat(Kind::Symbol("{")) {
            return self.fact_group(guard, unless, facts);
        }
        if unless {
            return Err(self.expected("`{` after `unless` guard"));
        }
        let body = self.conditional_branches(indent, guard)?;
        push_fact(facts, None, self.clause_conditions(indent, body)?.expr);
        Ok(())
    }

    fn fact_group(
        &mut self,
        guard: ParsedExpr,
        unless: bool,
        facts: &mut Vec<(String, Expr)>,
    ) -> Result<(), Error> {
        let exception = if unless {
            guard
        } else {
            guard.negate(self.pos())?
        };
        loop {
            let indent = self.current().indent;
            let label = self.fact_label()?;
            let pos = self.pos();
            let member = self.fact_expr(indent, label.is_some())?;
            push_fact(facts, label, exception.clone().disjoin(member, pos)?.expr);
            self.statement_break(indent)?;
            if self.eat(Kind::Symbol("}")) {
                return Ok(());
            }
        }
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

    fn clause(&mut self, indent: usize, after_label: bool) -> Result<ParsedExpr, Error> {
        let body = self.fact_expr(indent, after_label)?;
        self.clause_conditions(indent, body)
    }

    fn clause_conditions(&mut self, indent: usize, body: ParsedExpr) -> Result<ParsedExpr, Error> {
        if !self.continuing(indent) || !self.eat(Kind::Word("if")) {
            return Ok(body);
        }
        let pos = self.pos();
        let mut conditions = self.comma_list(indent, |p| p.parsed_expr(indent))?;
        if conditions.len() > 128 {
            return Err(self.pos().error("clause has more than 128 conditions"));
        }
        let last = conditions
            .pop()
            .expect("a guarded clause has a condition")
            .negate(pos)?;
        let exception = conditions
            .into_iter()
            .rev()
            .try_fold(last, |right, condition| {
                condition.negate(pos)?.disjoin(right, pos)
            })?;
        body.disjoin(exception, pos)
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
            _ => Err(p.expected("a quantifier annotation value")),
        })
    }
}
