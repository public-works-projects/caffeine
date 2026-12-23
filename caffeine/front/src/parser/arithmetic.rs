use caffeine_kernel::syntax::{
    ArithmeticRule, ArithmeticStep, DivisionLaw, DivisionStep, Error, division::Convention,
};

use super::{Kind, Parser, scalar::DIV_REAL};

impl<'a> Parser<'a> {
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
            "word" => Word,
            "cast" => Cast(self.arithmetic_reference(indent)?),
            "tighten" => Tighten(self.arithmetic_reference(indent)?),
            "floor_bounds" => FloorBounds,
            "integral" => Integral,
            "integral_from" => IntegralFrom(self.arithmetic_reference(indent)?),
            "split" => self.split_rule(indent)?,
            "floor_unique" => FloorUnique(
                self.arithmetic_reference(indent)?,
                self.arithmetic_reference(indent)?,
            ),
            "lin" => Lin(self.comma_list(indent, |p| {
                Ok((
                    p.signed_certificate_number(indent, true)?,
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
            "euclid" => self.division_rule(indent, Convention::Euclid)?,
            "trunc" => self.division_rule(indent, Convention::Trunc)?,
            "floor" => self.division_rule(indent, Convention::Floor)?,
            _ => return Err(token.pos.error(format!("unknown arithmetic rule `{rule}`"))),
        })
    }

    fn split_rule(&mut self, indent: usize) -> Result<ArithmeticRule, Error> {
        self.require_continuation(indent)?;
        let (variable, threshold) = self.parenthesized(|p| {
            let name = p.name("an integer variable")?;
            p.expect(Kind::Symbol(","), "a comma before the split threshold")?;
            Ok((name, p.certificate_number(indent)?))
        })?;
        let left = self.split_weights(indent, "left")?;
        let right = self.split_weights(indent, "right")?;
        Ok(ArithmeticRule::Split(Box::new(
            caffeine_kernel::syntax::IntegerSplit {
                variable,
                threshold,
                left,
                right,
            },
        )))
    }

    fn split_weights(
        &mut self,
        indent: usize,
        side: &'static str,
    ) -> Result<Vec<(String, String)>, Error> {
        self.require_continuation(indent)?;
        self.expect(Kind::Word(side), "a split arm and its linear combination")?;
        self.comma_list(indent, |p| {
            let weight = p.signed_certificate_number(indent, true)?;
            let name = p.reference(indent, true)?;
            Ok((weight, name))
        })
    }

    fn division_rule(
        &mut self,
        indent: usize,
        convention: Convention,
    ) -> Result<ArithmeticRule, Error> {
        self.require_continuation(indent)?;
        let Kind::Word(
            selector @ ("identity" | "lower" | "upper" | "quotient" | "remainder" | "zero_quotient"
            | "zero_remainder"),
        ) = self.current().kind
        else {
            return Err(self.expected(
                "`identity`, `lower`, `upper`, `quotient`, `remainder`, `zero_quotient`, or `zero_remainder` after the division convention",
            ));
        };
        self.bump();
        self.require_continuation(indent)?;
        let mut step = self.parenthesized(|p| {
            let dividend = p.expr(indent)?;
            p.expect(Kind::Symbol(","), "`,` before the divisor")?;
            let divisor = p.expr(indent)?;
            let law = match selector {
                "identity" => DivisionLaw::Identity,
                "zero_quotient" => DivisionLaw::ZeroQuotient,
                "zero_remainder" => DivisionLaw::ZeroRemainder,
                "lower" => DivisionLaw::Lower,
                "upper" => DivisionLaw::Upper,
                _ => {
                    p.expect(Kind::Symbol(","), "`,` before the quotient witness")?;
                    let q = p.certificate_number(indent)?;
                    p.expect(Kind::Symbol(","), "`,` before the remainder witness")?;
                    let r = p.certificate_number(indent)?;
                    if selector == "quotient" {
                        DivisionLaw::Quotient(q, r)
                    } else {
                        DivisionLaw::Remainder(q, r)
                    }
                }
            };
            Ok(DivisionStep {
                convention,
                law,
                dividend,
                divisor,
                guard: None,
            })
        })?;
        if self.continuing(indent) && self.eat(Kind::Word("from")) {
            step.guard = Some(self.arithmetic_reference(indent)?);
        }
        Ok(ArithmeticRule::Division(Box::new(step)))
    }

    fn arithmetic_reference(&mut self, indent: usize) -> Result<String, Error> {
        self.reference(indent, false)
    }

    fn reference(&mut self, indent: usize, local_guard: bool) -> Result<String, Error> {
        self.require_continuation(indent)?;
        if !self.at(Kind::Symbol("@")) {
            return self.name("an arithmetic reference");
        }
        let at = self.bump();
        let token = self.current();
        let label = match token.kind {
            Kind::Word("goal") => "goal",
            Kind::Word("guard") if local_guard => "guard",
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
        self.signed_certificate_number(indent, false)
    }

    fn signed_certificate_number(
        &mut self,
        indent: usize,
        rational: bool,
    ) -> Result<String, Error> {
        let start = self.current();
        self.require_continuation(indent)?;
        if rational && self.eat(Kind::Word(DIV_REAL)) {
            self.require_continuation(indent)?;
            let (left, right) = self.parenthesized(|p| {
                let left = p.signed_real_decimal(indent)?;
                p.expect(Kind::Symbol(","), "`,` between the divReal weight operands")?;
                Ok((left, p.signed_real_decimal(indent)?))
            })?;
            return self.scalars.rational_quotient(left, right, start.pos);
        }
        let negative = self.certificate_sign();
        self.require_continuation(indent)?;
        let value = match self.current().kind {
            Kind::Number(digits) if negative => format!("-{digits}"),
            Kind::Number(digits) => digits.into(),
            Kind::RealNumber(digits) if rational => {
                self.scalars.rational_pair(digits, negative, start.pos)?
            }
            _ if rational => return Err(self.expected("an integer or rational arithmetic weight")),
            _ => return Err(self.expected("an integer in the arithmetic certificate")),
        };
        self.bump();
        Ok(value)
    }

    fn certificate_sign(&mut self) -> bool {
        let negative = self.eat(Kind::Symbol("-"));
        if !negative {
            self.eat(Kind::Symbol("+"));
        }
        negative
    }

    fn signed_real_decimal(&mut self, indent: usize) -> Result<(&'a str, bool), Error> {
        self.require_continuation(indent)?;
        let negative = self.certificate_sign();
        self.require_continuation(indent)?;
        let Kind::RealNumber(digits) = self.current().kind else {
            return Err(self.expected("a signed Real decimal literal in the divReal weight"));
        };
        self.bump();
        Ok((digits, negative))
    }
}
