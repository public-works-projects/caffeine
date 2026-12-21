use caffeine_kernel::syntax::{Error, Expr};

use super::{Kind, Parser};

impl Parser<'_> {
    pub(super) fn expr(&mut self) -> Result<Expr, Error> {
        self.nested(Self::implication)
    }

    fn implication(&mut self) -> Result<Expr, Error> {
        // Quantifiers and implications extend to the right.
        if self.eat(Kind::Word("forall")) {
            let param = self.param()?;
            self.expect(Kind::Dot, "`.` after a quantified parameter")?;
            return Ok(Expr::Forall(param, Box::new(self.expr()?)));
        }

        let left = self.disjunction()?;
        if self.eat(Kind::Word("implies")) {
            Ok(Expr::Imp(Box::new(left), Box::new(self.expr()?)))
        } else {
            Ok(left)
        }
    }

    fn disjunction(&mut self) -> Result<Expr, Error> {
        let left = self.equality()?;
        if self.eat(Kind::Word("or")) {
            let right = self.nested(Self::disjunction)?;
            Ok(Expr::Or(Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn equality(&mut self) -> Result<Expr, Error> {
        let left = self.primary()?;
        if self.eat(Kind::Equal) {
            let right = self.primary()?;
            if self.at(Kind::Equal) {
                return Err(self.pos().error("chained equality requires parentheses"));
            }
            Ok(Expr::Eq(Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn primary(&mut self) -> Result<Expr, Error> {
        if self.eat(Kind::OpenParen) {
            let expr = self.expr()?;
            self.expect(Kind::CloseParen, "`)` after the expression")?;
            Ok(expr)
        } else if self.eat(Kind::Word("false")) {
            Ok(Expr::False)
        } else {
            self.application("an expression")
        }
    }

    pub(super) fn application(&mut self, description: &str) -> Result<Expr, Error> {
        let name = self.name(description)?;
        if self.at(Kind::OpenParen) {
            Ok(Expr::App(name, self.parens(Self::expr)?))
        } else {
            Ok(Expr::Name(name))
        }
    }
}
