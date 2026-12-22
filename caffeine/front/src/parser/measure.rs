//! The annotation is source evidence. Search may propose it, but parsing
//! never fills one in for an explicit case analysis.
use super::{Kind, Parser};
use caffeine_kernel::syntax::{Error, Expr, Level, Measure, Param};

impl Parser<'_> {
    pub(super) fn measure(&mut self, params: &[Param]) -> Result<Measure, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let levels = if self.at(Kind::Word("rank")) {
            vec![]
        } else {
            self.comma_list(start.indent, |p| p.level(params, start.indent))?
        };
        let rank = if self.continuing(start.indent) && self.eat(Kind::Word("rank")) {
            self.require_continuation(start.indent)?;
            let Kind::Number(n) = self.current().kind else {
                return Err(self.expected("a nonnegative phase rank"));
            };
            let n = n
                .parse()
                .map_err(|_| self.expected("a 32-bit nonnegative phase rank"))?;
            self.bump();
            n
        } else {
            0
        };
        self.statement_break(start.indent)?;
        if levels
            .iter()
            .any(|level| matches!(level, Level::Integer(_)))
        {
            // TERM-NUM builds the zero-floor strict and weak comparisons
            // even when these ranks are absent from the authored expression.
            self.scalars.number("0");
            self.scalars.register_operator("<");
            self.scalars.register_operator("<=");
        }
        Ok(Measure { levels, rank })
    }

    fn position(&mut self, params: &[Param]) -> Result<usize, Error> {
        let pos = self.pos();
        let name = self.name("a measured parameter")?;
        params
            .iter()
            .position(|p| p.name == name)
            .ok_or_else(|| pos.error(format!("Unknown measured parameter '{name}'")))
    }

    fn level(&mut self, params: &[Param], indent: usize) -> Result<Level, Error> {
        if let Kind::Word(kind @ ("max" | "min" | "multiset")) = self.current().kind
            && self.tokens[self.index + 1].kind == Kind::Symbol("(")
        {
            return self.collection_level(kind, params);
        }
        let start = self.index;
        // Once a comma is read, the next level may start on a new line.
        let expression = self.statement_expr(indent)?.expr;
        if self.index == start + 1
            && let Expr::Name(name) = &expression
            && let Some(index) = params
                .iter()
                .position(|p| p.name == *name && p.sort != "Int")
        {
            return Ok(Level::Param(index));
        }
        Ok(Level::Integer(expression))
    }

    fn collection_level(&mut self, kind: &str, params: &[Param]) -> Result<Level, Error> {
        self.bump();
        let indices = self.arguments(|p| p.position(params))?;
        if indices.is_empty() {
            return Err(self.expected("one or more measured parameters"));
        }
        Ok(match kind {
            "max" => Level::Max(indices),
            "min" => Level::Min(indices),
            _ => Level::Multiset(indices),
        })
    }
}
