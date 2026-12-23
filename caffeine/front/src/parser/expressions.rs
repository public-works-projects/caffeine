use caffeine_kernel::syntax::{Error, Expr, Param, Pos};

mod word;

use super::{
    Kind, Parser,
    scalar::{DIV_REAL, REAL_DIVISION_RANK},
};

const IMPLIES: u8 = 1;
const OR: u8 = 2;
const AND: u8 = 3;
const NOT: u8 = 4;
const COMPARE: u8 = 5;
const ADD: u8 = 6;
const MUL: u8 = 7;
const SIGN: u8 = 8;

pub(super) struct ParsedExpr {
    pub(super) expr: Expr,
    height: usize,
}

impl ParsedExpr {
    fn leaf(expr: Expr) -> Self {
        Self { expr, height: 1 }
    }

    fn new(expr: Expr, height: usize, pos: Pos) -> Result<Self, Error> {
        require_height(height, pos)?;
        Ok(Self { expr, height })
    }

    pub(super) fn negate(self, pos: Pos) -> Result<Self, Error> {
        Self::new(negated(self.expr), self.height + 1, pos)
    }

    pub(super) fn quantify(
        mut self,
        params: Vec<Param>,
        exists: bool,
        pos: Pos,
    ) -> Result<Self, Error> {
        self.height += params.len() * if exists { 3 } else { 1 };
        require_height(self.height, pos)?;
        for param in params.into_iter().rev() {
            self.expr = if exists {
                negated(Expr::Forall(param, Box::new(negated(self.expr))))
            } else {
                Expr::Forall(param, Box::new(self.expr))
            };
        }
        Ok(self)
    }
}

fn require_height(height: usize, pos: Pos) -> Result<(), Error> {
    if height > 256 {
        return Err(pos.error("source expression depth exceeds 256 levels"));
    }
    Ok(())
}

fn negated(expr: Expr) -> Expr {
    Expr::Imp(Box::new(expr), Box::new(Expr::False))
}

fn conjunction(left: Expr, right: Expr) -> Expr {
    negated(Expr::Or(Box::new(negated(left)), Box::new(negated(right))))
}

impl Parser<'_> {
    pub(super) fn expr(&mut self, indent: usize) -> Result<Expr, Error> {
        self.parsed_expr(indent).map(|parsed| parsed.expr)
    }

    pub(super) fn parsed_expr(&mut self, indent: usize) -> Result<ParsedExpr, Error> {
        self.expression_at(indent, 0, true)
    }

    pub(super) fn statement_expr(&mut self, indent: usize) -> Result<ParsedExpr, Error> {
        self.expression_at(indent, 0, false)
    }

    fn expression_at(
        &mut self,
        indent: usize,
        minimum: u8,
        continuation: bool,
    ) -> Result<ParsedExpr, Error> {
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
                let token = p.bump();
                let right = p.expression_at(
                    indent,
                    op.precedence + u8::from(op.left_associative()),
                    true,
                )?;
                left = p.apply_operator(op, left, right, token.pos)?;
            }
            Ok(left)
        })
    }

    fn prefix(&mut self, indent: usize, minimum: u8) -> Result<ParsedExpr, Error> {
        match self.current().kind {
            Kind::Word("forall" | "exists") => self.quantifier(indent),
            Kind::Word("if") => self.conditional(indent),
            Kind::Word("not") if minimum <= NOT => {
                let pos = self.bump().pos;
                self.expression_at(indent, NOT, true)?.negate(pos)
            }
            Kind::Word("false") => {
                self.bump();
                Ok(ParsedExpr::leaf(Expr::False))
            }
            Kind::Word("true") => {
                let pos = self.bump().pos;
                ParsedExpr::new(negated(Expr::False), 2, pos)
            }
            Kind::Number(_) | Kind::RealNumber(_) => self.literal(false, self.pos()),
            Kind::Symbol("-") => self.arithmetic_negation(indent),
            Kind::Symbol("(") => self.parenthesized(|p| p.parsed_expr(indent)),
            _ => self.parsed_application(indent),
        }
    }

    fn arithmetic_negation(&mut self, indent: usize) -> Result<ParsedExpr, Error> {
        let pos = self.bump().pos;
        self.require_continuation(indent)?;
        if matches!(self.current().kind, Kind::Number(_) | Kind::RealNumber(_)) {
            return self.literal(true, pos);
        }
        let operand = self.expression_at(indent, SIGN, true)?;
        ParsedExpr::new(self.scalars.negative(operand.expr), operand.height + 1, pos)
    }

    fn literal(&mut self, negative: bool, pos: Pos) -> Result<ParsedExpr, Error> {
        let value = match self.bump().kind {
            Kind::Number(digits) if negative => self.scalars.number(&format!("-{digits}")),
            Kind::Number(digits) => self.scalars.number(digits),
            Kind::RealNumber(digits) => self.scalars.real_number(digits, negative, pos)?,
            _ => unreachable!("literal token checked"),
        };
        Ok(ParsedExpr::leaf(value))
    }

    fn quantifier(&mut self, indent: usize) -> Result<ParsedExpr, Error> {
        let token = self.bump();
        let exists = token.kind == Kind::Word("exists");
        let params = self.comma_list(indent, |p| p.param_on(indent))?;
        if params.len() > 96 {
            return Err(token.pos.error("quantifier has more than 96 binders"));
        }
        let annotations = self.annotations(token.pos, indent)?;
        if annotations.has_values() {
            self.document.annotations.push(annotations);
        }
        self.require_continuation(indent)?;
        self.expect(Kind::Symbol("."), "`.` after quantified binders")?;
        self.parsed_expr(indent)?
            .quantify(params, exists, token.pos)
    }

    fn conditional(&mut self, indent: usize) -> Result<ParsedExpr, Error> {
        self.bump();
        let guard = self.parsed_expr(indent)?;
        self.conditional_branches(indent, guard)
    }

    fn conditional_branches(
        &mut self,
        indent: usize,
        guard: ParsedExpr,
    ) -> Result<ParsedExpr, Error> {
        self.require_continuation(indent)?;
        self.expect(Kind::Word("then"), "`then` after conditional guard")?;
        let positive = self.parsed_expr(indent)?;
        self.require_continuation(indent)?;
        self.expect(Kind::Word("else"), "`else` after conditional branch")?;
        let negative = self.parsed_expr(indent)?;
        self.scalars.ite_used = true;
        application("$ite".into(), vec![guard, positive, negative], self.pos())
    }

    pub(super) fn application(&mut self, indent: usize) -> Result<Expr, Error> {
        self.parsed_application(indent).map(|parsed| parsed.expr)
    }

    fn parsed_application(&mut self, indent: usize) -> Result<ParsedExpr, Error> {
        let pos = self.pos();
        let start = self.current().start;
        if let Kind::Word(source) = self.current().kind
            && (source == "word" || caffeine_kernel::syntax::word::rank(source).is_some())
        {
            return self.word_call(source, indent);
        }
        if self.eat(Kind::Word(DIV_REAL)) {
            self.require_continuation(indent)?;
            let args = self.arguments(|p| p.parsed_expr(indent))?;
            if args.len() != 2 {
                return Err(pos.error("divReal requires two Real arguments"));
            }
            self.record_division(start);
            self.scalars.real_division();
            return application(REAL_DIVISION_RANK.into(), args, pos);
        }
        if let Kind::Word(word) = self.current().kind
            && let Some(conversion) = super::mixed::source(word)
        {
            let token = self.bump();
            self.require_continuation(indent)?;
            let args = self.arguments(|p| p.parsed_expr(indent))?;
            if args.len() != 1 {
                return Err(pos.error(format!("{word} requires one {} argument", conversion.input)));
            }
            self.document.contextual.insert(token.start);
            self.scalars.conversion(conversion);
            return application(conversion.rank.into(), args, pos);
        }
        if let Kind::Word(word) = self.current().kind
            && let Some(rank) = caffeine_kernel::syntax::division::rank(word)
        {
            self.bump();
            self.require_continuation(indent)?;
            if !self.at(Kind::Symbol("(")) {
                return Err(self.expected("two integer arguments in parentheses"));
            }
            let args = self.arguments(|p| p.parsed_expr(indent))?;
            if args.len() != 2 {
                return Err(pos.error(format!("{word} requires two integer arguments")));
            }
            self.record_division(start);
            self.scalars.division(rank);
            return application(rank.into(), args, pos);
        }
        let name = self.applied_name("an expression", indent)?;
        if self.at(Kind::Symbol("(")) && self.continuing(indent) {
            application(name, self.arguments(|p| p.parsed_expr(indent))?, pos)
        } else {
            Ok(ParsedExpr::leaf(Expr::Name(name)))
        }
    }

    fn apply_operator(
        &mut self,
        op: Operator,
        left: ParsedExpr,
        right: ParsedExpr,
        pos: Pos,
    ) -> Result<ParsedExpr, Error> {
        let right = if op.spelling == "-" {
            ParsedExpr::new(self.scalars.negative(right.expr), right.height + 1, pos)?
        } else {
            right
        };
        let height = left.height.max(right.height);
        let (left, right) = (left.expr, right.expr);
        let (expr, added) = match op.spelling {
            "implies" => (Expr::Imp(Box::new(left), Box::new(right)), 1),
            "or" => (Expr::Or(Box::new(left), Box::new(right)), 1),
            "and" => (conjunction(left, right), 3),
            "=" => (Expr::Eq(Box::new(left), Box::new(right)), 1),
            "!=" => (negated(Expr::Eq(Box::new(left), Box::new(right))), 2),
            "-" => (self.scalars.operator("+", left, right), 1),
            symbol => (self.scalars.operator(symbol, left, right), 1),
        };
        ParsedExpr::new(expr, height + added, pos)
    }
}

fn application(name: String, args: Vec<ParsedExpr>, pos: Pos) -> Result<ParsedExpr, Error> {
    let height = 1 + args.iter().map(|arg| arg.height).max().unwrap_or(0);
    let args = args.into_iter().map(|arg| arg.expr).collect();
    ParsedExpr::new(Expr::App(name, args), height, pos)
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
            Kind::Symbol(op @ ("+" | "-")) => (op, ADD),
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
