//! Parser for the source and snapshot notation used by `close`.
mod declarations;
mod edits;
mod expressions;
mod facts;
mod lexer;
mod proofs;
mod scalar;
mod snapshots;
#[cfg(test)]
mod tests;

use caffeine_kernel::syntax::{Decl, Error, Expr, Param, Pos};
use std::collections::BTreeMap;

pub use edits::insert;
use lexer::{Kind, Token, lex};

const EXPRESSION_WORK: usize = 1024;

#[derive(Debug, Default)]
pub struct Document {
    pub decls: Vec<Decl>,
    pub slots: Vec<Slot>,
    pub triggers: BTreeMap<String, Vec<Vec<Expr>>>,
    pub trigger_binders: BTreeMap<String, Vec<Param>>,
    pub annotations: Vec<QuantifierAnnotations>,
    /// The original text of a verified lossless snapshot, when the file is one.
    pub snapshot: Option<String>,
    /// Number of internal scalar ranks added to the source declaration sequence.
    pub synthetic_decls: usize,
}

#[derive(Clone, Debug)]
pub struct Slot {
    pub theorem: String,
    pub case: Option<String>,
    pub insert: usize,
    pub indent: String,
    pub complete: bool,
    /// Starts at the first proof token or at the enclosing `}` for a missing proof.
    pub body_start: usize,
    /// Ends immediately after `close`, or before the enclosing `}` if it is absent.
    pub body_end: usize,
}

#[derive(Clone, Debug)]
pub struct QuantifierAnnotations {
    pub pos: Pos,
    pub qid: Option<String>,
    pub skid: Option<String>,
    pub weight: Option<u32>,
    pub triggers: Vec<Vec<Expr>>,
    pub no_patterns: Vec<Expr>,
}

pub fn parse(source: &str) -> Result<Document, Error> {
    let tokens = lex(source)?;
    let lossless_snapshot =
        snapshots::candidate(&tokens) && caffeine_discovery::snapshot::reopen(source).is_ok();
    let mut parser = Parser {
        source,
        tokens,
        index: 0,
        depth: 0,
        expression_remaining: EXPRESSION_WORK,
        parens: 0,
        document: Document::default(),
        scalars: scalar::Scalars::default(),
    };
    while !parser.at(Kind::End) {
        let decl = parser.declaration()?;
        parser.document.decls.push(decl);
    }
    if lossless_snapshot {
        snapshots::attach(&mut parser.document, source);
    }
    parser.document.synthetic_decls = parser.scalars.declare(&mut parser.document.decls);
    Ok(parser.document)
}

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Token<'a>>,
    index: usize,
    depth: usize,
    expression_remaining: usize,
    parens: usize,
    document: Document,
    scalars: scalar::Scalars,
}

impl<'a> Parser<'a> {
    fn current(&self) -> Token<'a> {
        self.tokens[self.index]
    }

    fn pos(&self) -> Pos {
        self.current().pos
    }

    fn at(&self, kind: Kind<'_>) -> bool {
        self.current().kind == kind
    }

    fn bump(&mut self) -> Token<'a> {
        let token = self.current();
        debug_assert_ne!(token.kind, Kind::End);
        self.index += 1;
        token
    }

    fn eat(&mut self, kind: Kind<'_>) -> bool {
        if !self.at(kind) {
            return false;
        }
        self.bump();
        true
    }

    fn expect(&mut self, kind: Kind<'_>, label: &str) -> Result<(), Error> {
        if self.eat(kind) {
            Ok(())
        } else {
            Err(self.expected(label))
        }
    }

    fn expected(&self, expected: &str) -> Error {
        let token = self.current();
        let found = if token.kind == Kind::End {
            "end of input".to_owned()
        } else {
            format!("`{}`", token.text(self.source))
        };
        token
            .pos
            .error(format!("expected {expected}, found {found}"))
    }

    fn name(&mut self, label: &str) -> Result<String, Error> {
        let Kind::Word(word) = self.current().kind else {
            return Err(self.expected(label));
        };
        if word == "Int" {
            return Err(self.pos().error("`Int` is a built-in sort"));
        }
        if reserved(word) {
            return Err(self.expected(label));
        }
        self.bump();
        Ok(word.into())
    }

    fn sort(&mut self) -> Result<String, Error> {
        if self.eat(Kind::Word("Int")) {
            self.scalars.int_used = true;
            Ok("Int".into())
        } else {
            self.name("a sort name")
        }
    }

    fn param(&mut self) -> Result<Param, Error> {
        self.param_on(self.current().indent)
    }

    fn param_on(&mut self, indent: usize) -> Result<Param, Error> {
        self.require_continuation(indent)?;
        let name = self.name("a binder name")?;
        self.require_continuation(indent)?;
        self.expect(Kind::Symbol(":"), "`:` after binder name")?;
        self.require_continuation(indent)?;
        let sort = self.sort()?;
        Ok(Param { name, sort })
    }

    fn comma_list<T>(
        &mut self,
        indent: usize,
        mut element: impl FnMut(&mut Self) -> Result<T, Error>,
    ) -> Result<Vec<T>, Error> {
        let mut list = vec![element(self)?];
        while self.continuing(indent) && self.eat(Kind::Symbol(",")) {
            list.push(element(self)?);
        }
        Ok(list)
    }

    fn parenthesized<T>(
        &mut self,
        body: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        self.expect(Kind::Symbol("("), "`(`")?;
        self.parens += 1;
        let result = body(self);
        self.parens -= 1;
        let result = result?;
        self.expect(Kind::Symbol(")"), "`)`")?;
        Ok(result)
    }

    fn arguments<T>(
        &mut self,
        element: impl FnMut(&mut Self) -> Result<T, Error>,
    ) -> Result<Vec<T>, Error> {
        self.parenthesized(|p| {
            if p.at(Kind::Symbol(")")) {
                Ok(Vec::new())
            } else {
                p.comma_list(0, element)
            }
        })
    }

    fn nested<T>(&mut self, body: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
        if self.depth == 128 {
            return Err(self.pos().error("source nesting exceeds 128 levels"));
        }
        if self.depth == 0 {
            self.expression_remaining = EXPRESSION_WORK;
        }
        self.consume_expression_work(1)?;
        self.depth += 1;
        let result = body(self);
        self.depth -= 1;
        result
    }

    fn consume_expression_work(&mut self, units: usize) -> Result<(), Error> {
        self.expression_remaining = self
            .expression_remaining
            .checked_sub(units)
            .ok_or_else(|| self.pos().error("source expression work limit exceeded"))?;
        Ok(())
    }

    fn continuing(&self, indent: usize) -> bool {
        self.parens > 0
            || self.current().indent > indent
            || self
                .index
                .checked_sub(1)
                .is_none_or(|previous| self.current().pos.line == self.tokens[previous].pos.line)
    }

    fn statement_break(&self, indent: usize) -> Result<(), Error> {
        if self.at(Kind::Symbol("}")) || self.at(Kind::End) || !self.continuing(indent) {
            Ok(())
        } else {
            Err(self.expected("a statement break"))
        }
    }

    fn require_continuation(&self, indent: usize) -> Result<(), Error> {
        if self.continuing(indent) {
            Ok(())
        } else {
            Err(self.expected("a token on this line or deeper"))
        }
    }
}

fn reserved(word: &str) -> bool {
    matches!(
        word,
        "sort"
            | "constant"
            | "function"
            | "predicate"
            | "data"
            | "def"
            | "rule"
            | "theorem"
            | "show"
            | "trigger"
            | "no_pattern"
            | "induction"
            | "with"
            | "use"
            | "close"
            | "forall"
            | "exists"
            | "not"
            | "and"
            | "or"
            | "implies"
            | "if"
            | "then"
            | "else"
            | "unless"
            | "false"
            | "true"
    )
}
