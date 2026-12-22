//! The annotation is source evidence. Search may propose it, but parsing
//! never fills one in for an explicit case analysis.
use super::{Kind, Parser};
use caffeine_kernel::syntax::{Error, Level, Measure, Param};

impl Parser<'_> {
    pub(super) fn measure(&mut self, params: &[Param]) -> Result<Measure, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let levels = if self.at(Kind::Word("rank")) {
            vec![]
        } else {
            self.comma_list(start.indent, |p| p.level(params))?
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

    fn level(&mut self, params: &[Param]) -> Result<Level, Error> {
        let Kind::Word(kind @ ("max" | "min" | "multiset")) = self.current().kind else {
            return Ok(Level::Param(self.position(params)?));
        };
        if !self
            .tokens
            .get(self.index + 1)
            .is_some_and(|t| t.kind == Kind::Symbol("("))
        {
            return Ok(Level::Param(self.position(params)?));
        }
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
