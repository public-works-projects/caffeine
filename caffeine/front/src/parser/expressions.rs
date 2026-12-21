use caffeine_kernel::syntax::{Error, Expr};

use super::{Kind, Parser};

const IMPLIES: u8 = 1;
const OR: u8 = 2;
const AND: u8 = 3;
const NOT: u8 = 4;
const COMPARE: u8 = 5;
const ADD: u8 = 6;
const MUL: u8 = 7;

pub(super) fn negated(expr: Expr) -> Expr {
    Expr::Imp(Box::new(expr), Box::new(Expr::False))
}

fn conjunction(left: Expr, right: Expr) -> Expr {
    negated(Expr::Or(Box::new(negated(left)), Box::new(negated(right))))
}

impl Parser<'_> {
    pub(super) fn expr(&mut self, indent: usize) -> Result<Expr, Error> {
        self.expression_at(indent, 0, true)
    }

    pub(super) fn statement_expr(&mut self, indent: usize) -> Result<Expr, Error> {
        self.expression_at(indent, 0, false)
    }

    fn expression_at(
        &mut self,
        indent: usize,
        minimum: u8,
        continuation: bool,
    ) -> Result<Expr, Error> {
        self.nested(|p| {
            if continuation && !p.continuing(indent) {
                return Err(p.expected("an expression on this line or deeper"));
            }
            let mut left = p.prefix(indent, minimum)?;
            let mut compared = false;
            let mut operators = 0;
            while p.continuing(indent)
                && let Some(op) = Operator::read(p.current().kind)
                && op.precedence >= minimum
            {
                if (op.precedence == COMPARE && compared) || operators == 128 {
                    return Err(p
                        .pos()
                        .error("parentheses required around this operator chain"));
                }
                operators += 1;
                compared |= op.precedence == COMPARE;
                p.bump();
                let right = p.expression_at(
                    indent,
                    op.precedence + u8::from(op.left_associative()),
                    true,
                )?;
                left = p.apply_operator(op, left, right);
            }
            Ok(left)
        })
    }

    fn prefix(&mut self, indent: usize, minimum: u8) -> Result<Expr, Error> {
        match self.current().kind {
            Kind::Word("forall" | "exists") => self.quantifier(indent),
            Kind::Word("if") => self.conditional(indent),
            Kind::Word("not") if minimum <= NOT => {
                self.bump();
                Ok(negated(self.expression_at(indent, NOT, true)?))
            }
            Kind::Word("false") => {
                self.bump();
                Ok(Expr::False)
            }
            Kind::Word("true") => {
                self.bump();
                Ok(negated(Expr::False))
            }
            Kind::Number(number) => {
                self.bump();
                Ok(self.scalars.number(number))
            }
            Kind::Symbol("(") => self.parenthesized(|p| p.expr(indent)),
            _ => self.application(indent),
        }
    }

    fn quantifier(&mut self, indent: usize) -> Result<Expr, Error> {
        let token = self.bump();
        let exists = token.kind == Kind::Word("exists");
        let params = self.comma_list(indent, |p| p.param_on(indent))?;
        if params.len() > 96 {
            return Err(token.pos.error("quantifier has more than 96 binders"));
        }
        self.consume_expression_work(params.len() - 1)?;
        let annotations = self.annotations(token.pos, indent)?;
        if annotations.has_values() {
            self.document.annotations.push(annotations);
        }
        self.require_continuation(indent)?;
        self.expect(Kind::Symbol("."), "`.` after quantified binders")?;
        let mut result = self.expr(indent)?;
        for param in params.into_iter().rev() {
            result = if exists {
                negated(Expr::Forall(param, Box::new(negated(result))))
            } else {
                Expr::Forall(param, Box::new(result))
            };
        }
        Ok(result)
    }

    fn conditional(&mut self, indent: usize) -> Result<Expr, Error> {
        self.bump();
        let guard = self.expr(indent)?;
        self.conditional_branches(indent, guard)
    }

    pub(super) fn conditional_branches(
        &mut self,
        indent: usize,
        guard: Expr,
    ) -> Result<Expr, Error> {
        self.require_continuation(indent)?;
        self.expect(Kind::Word("then"), "`then` after conditional guard")?;
        let positive = self.expr(indent)?;
        self.require_continuation(indent)?;
        self.expect(Kind::Word("else"), "`else` after conditional branch")?;
        let negative = self.expr(indent)?;
        self.scalars.ite_used = true;
        Ok(Expr::App("$ite".into(), vec![guard, positive, negative]))
    }

    pub(super) fn application(&mut self, indent: usize) -> Result<Expr, Error> {
        let name = self.name("an expression")?;
        if self.at(Kind::Symbol("(")) && self.continuing(indent) {
            Ok(Expr::App(name, self.arguments(|p| p.expr(indent))?))
        } else {
            Ok(Expr::Name(name))
        }
    }

    fn apply_operator(&mut self, op: Operator, left: Expr, right: Expr) -> Expr {
        match op.spelling {
            "implies" => Expr::Imp(Box::new(left), Box::new(right)),
            "or" => Expr::Or(Box::new(left), Box::new(right)),
            "and" => conjunction(left, right),
            "=" => Expr::Eq(Box::new(left), Box::new(right)),
            "!=" => negated(Expr::Eq(Box::new(left), Box::new(right))),
            symbol => self.scalars.operator(symbol, left, right),
        }
    }
}

#[derive(Clone, Copy)]
struct Operator {
    spelling: &'static str,
    precedence: u8,
}

impl Operator {
    fn read(token: Kind<'_>) -> Option<Self> {
        let (spelling, precedence) = match token {
            Kind::Word("implies") => ("implies", IMPLIES),
            Kind::Word("or") => ("or", OR),
            Kind::Word("and") => ("and", AND),
            Kind::Symbol(op @ ("=" | "!=" | "<" | "<=" | ">" | ">=")) => (op, COMPARE),
            Kind::Symbol("+") => ("+", ADD),
            Kind::Symbol("*") => ("*", MUL),
            _ => return None,
        };
        Some(Self {
            spelling,
            precedence,
        })
    }

    fn left_associative(self) -> bool {
        self.precedence >= COMPARE
    }
}
