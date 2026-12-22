use caffeine_kernel::syntax::{ArithmeticRule, ArithmeticStep, Error};

use super::{Kind, Parser};

impl Parser<'_> {
    pub(super) fn arithmetic_line(&mut self) -> Result<ArithmeticStep, Error> {
        let start = self.bump();
        let indent = start.indent;
        self.require_continuation(indent)?;
        let name = self.name("an arithmetic line name")?;
        self.require_continuation(indent)?;
        self.expect(Kind::Symbol(":"), "`:` after arithmetic line name")?;
        let conclusion = self.expr(indent)?;
        self.require_continuation(indent)?;
        self.expect(Kind::Word("by"), "`by` after arithmetic conclusion")?;
        let rule = self.arithmetic_rule(indent)?;
        self.statement_break(indent)?;
        Ok(ArithmeticStep {
            pos: start.pos,
            name,
            conclusion,
            rule,
        })
    }

    fn arithmetic_rule(&mut self, indent: usize) -> Result<ArithmeticRule, Error> {
        use ArithmeticRule::*;

        self.require_continuation(indent)?;
        let token = self.current();
        let Kind::Word(rule) = token.kind else {
            return Err(self.expected("an arithmetic rule"));
        };
        self.bump();
        Ok(match rule {
            "norm" => Norm,
            "lin" => Lin(self.comma_list(indent, |p| {
                Ok((
                    p.certificate_number(indent)?,
                    p.arithmetic_reference(indent)?,
                ))
            })?),
            "round" => Round(
                self.arithmetic_reference(indent)?,
                self.certificate_number(indent)?,
            ),
            "product" => Product(
                self.arithmetic_reference(indent)?,
                self.arithmetic_reference(indent)?,
            ),
            "square" => Square(self.expr(indent)?),
            "scale" => Scale(self.arithmetic_reference(indent)?, self.expr(indent)?),
            "antisymm" => Antisymm(
                self.arithmetic_reference(indent)?,
                self.arithmetic_reference(indent)?,
            ),
            _ => return Err(token.pos.error(format!("unknown arithmetic rule `{rule}`"))),
        })
    }

    fn arithmetic_reference(&mut self, indent: usize) -> Result<String, Error> {
        self.require_continuation(indent)?;
        if !self.at(Kind::Symbol("@")) {
            return self.name("an arithmetic reference");
        }
        let at = self.bump();
        let token = self.current();
        let label = match token.kind {
            Kind::Word("goal") => "goal",
            Kind::Number(index) => index.trim_start_matches('0'),
            _ => "",
        };
        if token.start != at.end || label.is_empty() {
            return Err(at
                .pos
                .error("expected `@goal` or a one-based `@` use index"));
        }
        self.bump();
        Ok(format!("@{label}"))
    }

    fn certificate_number(&mut self, indent: usize) -> Result<String, Error> {
        self.require_continuation(indent)?;
        let sign = if self.eat(Kind::Symbol("-")) {
            "-"
        } else {
            self.eat(Kind::Symbol("+"));
            ""
        };
        self.require_continuation(indent)?;
        let Kind::Number(digits) = self.current().kind else {
            return Err(self.expected("an integer in the arithmetic certificate"));
        };
        self.bump();
        Ok(format!("{sign}{digits}"))
    }
}
