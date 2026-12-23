//! R-ORDER-01. Parse the scrutinee as an ordinary term and preserve authored
//! constructor order. Replay resolves the datatype and checks its patterns.
use caffeine_kernel::syntax::{BranchTest, Error, Expr, Param};
use std::{collections::BTreeSet, ops::Range};

use super::{Kind, Parser, Token, guarded::GuardedArms, offers::SharedOffers};

pub(super) struct MatchHeader<'a> {
    pub(super) start: Token<'a>,
    value: Expr,
    span: Range<usize>,
    bare: bool,
}

impl MatchHeader<'_> {
    pub(super) fn bare_parameter(&self, params: &[Param]) -> Option<&str> {
        let Expr::Name(name) = &self.value else {
            return None;
        };
        (self.bare && params.iter().any(|param| param.name == *name)).then_some(name)
    }
}

pub(super) struct ConstructorPattern<'a> {
    pub(super) start: Token<'a>,
    pub(super) constructor: String,
    pub(super) fields: Vec<String>,
    pub(super) field_spans: Vec<Range<usize>>,
}

impl<'a> Parser<'a> {
    pub(super) fn match_header(&mut self) -> Result<MatchHeader<'a>, Error> {
        let start = self.bump();
        let first = self.current();
        let expression = self.index;
        let value = self.expr(start.indent)?;
        let bare = self.index == expression + 1;
        let span = first.start..self.last_end();
        if first.kind == Kind::Word("compare")
            && matches!(&value, Expr::App(name, _) if name == "compare")
        {
            self.document.contextual.insert(first.start);
        }
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before constructor arms")?;
        Ok(MatchHeader {
            start,
            value,
            span,
            bare,
        })
    }

    pub(super) fn constructor_pattern(&mut self) -> Result<ConstructorPattern<'a>, Error> {
        let start = self.current();
        let constructor = self.name("a constructor name")?;
        if self.at_sort_tuple(start.indent) {
            return Err(self.pos().error(
                "write a bare constructor name in an arm; its sort comes from the scrutinee",
            ));
        }
        if matches!(constructor.as_str(), "Less" | "Equal" | "Greater") {
            self.document.contextual.insert(start.start);
        }
        let mut field_spans = Vec::new();
        let fields = if self.continuing(start.indent) && self.at(Kind::Symbol("(")) {
            self.arguments(|p| {
                let token = p.current();
                field_spans.push(token.start..token.end);
                p.declared_name("a field name")
            })?
        } else {
            Vec::new()
        };
        Ok(ConstructorPattern {
            start,
            constructor,
            fields,
            field_spans,
        })
    }

    pub(super) fn expression_match_arms(
        &mut self,
        theorem: &str,
        header: MatchHeader<'_>,
        indent: &str,
        inherited: Option<SharedOffers>,
    ) -> Result<GuardedArms, Error> {
        if self.at(Kind::Symbol("}")) {
            return Err(self.expected("a constructor arm in `match`"));
        }
        let fallback = format!("{indent}    ");
        let mut names = BTreeSet::new();
        let mut patterns = Vec::new();
        let mut arms = Vec::new();
        while !self.eat(Kind::Symbol("}")) {
            let ConstructorPattern {
                start,
                constructor,
                fields,
                field_spans,
            } = self.constructor_pattern()?;
            if !names.insert(constructor.clone()) {
                return Err(start
                    .pos
                    .error(format!("repeated constructor arm `{constructor}`")));
            }
            if self.at(Kind::Word("with")) {
                return Err(self
                    .pos()
                    .error("expression match arms cannot bind induction hypotheses"));
            }
            let pattern_span = start.start..self.last_end();
            let (arm, mut scope) = self.indented_arm(
                theorem,
                &constructor,
                start,
                pattern_span,
                &fallback,
                inherited.clone(),
            )?;
            scope.fields = field_spans;
            patterns.push((constructor, fields));
            arms.push((arm, scope));
        }
        Ok(GuardedArms {
            test: BranchTest::Match {
                value: Box::new(header.value),
                patterns,
            },
            arms,
            guards: vec![header.span],
        })
    }
}
