//! Parser for the source and snapshot notation used by `close`.
mod arithmetic;
mod close;
mod datatypes;
mod declarations;
mod defined;
mod edits;
mod expressions;
mod facts;
mod guarded;
mod lexer;
mod matching;
mod measure;
pub(crate) mod mixed;
mod offers;
mod proofs;
mod scalar;
mod snapshots;
mod sorts;
mod spans;
mod specs;
#[cfg(test)]
mod tests;

use caffeine_kernel::{
    Obligation,
    syntax::{Decl, Error, Expr, Param, Pos},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

pub use edits::insert;
pub(crate) use edits::insert_working;
pub(crate) use lexer::token_range;
use lexer::{Kind, Token, lex};
pub use lexer::{Lexeme, LexemeKind, tokenize};
pub use offers::Offers;
pub(crate) use spans::SourcePoint;

#[derive(Debug, Default)]
pub struct Document {
    pub decls: Vec<Decl>,
    /// Named top-level specs in source order, including equations consumed by `defined`.
    pub spec_names: Vec<String>,
    pub slots: Vec<Slot>,
    pub(crate) measure_slots: BTreeMap<String, std::ops::Range<usize>>,
    source_index: spans::SourceIndex,
    contextual: BTreeSet<usize>,
    pub triggers: BTreeMap<String, Vec<Vec<Expr>>>,
    pub trigger_binders: BTreeMap<String, Vec<Param>>,
    pub annotations: Vec<QuantifierAnnotations>,
    /// The original text of a verified lossless snapshot, when the file is one.
    pub snapshot: Option<String>,
    /// Number of internal scalar ranks added to the source declaration sequence.
    pub synthetic_decls: usize,
    builtin_sorts: BTreeSet<usize>,
}

impl Document {
    /// True at the starting UTF-8 byte of a comparison header, outcome,
    /// or ordered default. The same word elsewhere can be an ordinary name.
    pub fn contextual_keyword(&self, start: usize) -> bool {
        self.contextual.contains(&start)
    }

    /// True at the starting UTF-8 byte of `Bool`, `Int` or `Real` used as a sort.
    pub fn builtin_sort(&self, start: usize) -> bool {
        self.builtin_sorts.contains(&start)
    }

    pub(crate) fn point_at(&self, offset: usize) -> Option<SourcePoint> {
        self.source_index.point(offset)
    }

    pub(crate) fn premise_span(&self, theorem: &str, label: &str) -> Option<Range<usize>> {
        self.source_index.premise(theorem, label)
    }

    pub(crate) fn step_span(
        &self,
        theorem: &str,
        path: &[usize],
        index: usize,
    ) -> Option<Range<usize>> {
        self.source_index
            .scope(theorem, path)?
            .lines
            .get(index)
            .cloned()
    }

    /// Returns the authored head in canonical notation and UTF-8 byte ranges of its arguments.
    /// Supply the offset of the step's `use` keyword.
    pub fn use_site(&self, start: usize) -> Option<(&str, &[Range<usize>])> {
        self.source_index.use_site(start)
    }

    pub(crate) fn arm_span(&self, theorem: &str, path: &[usize]) -> Option<Range<usize>> {
        self.source_index.scope(theorem, path)?.header.clone()
    }

    pub(crate) fn guard_span(&self, theorem: &str, index: usize) -> Option<Range<usize>> {
        self.source_index
            .scope(theorem, &[])?
            .guards
            .get(index)
            .cloned()
    }

    pub(crate) fn search_events(
        &self,
        theorem: &str,
        case: Option<&str>,
    ) -> Vec<(Pos, Option<String>)> {
        self.source_index.search_events(theorem, case)
    }
}

#[derive(Clone, Debug)]
pub struct Slot {
    pub theorem: String,
    pub case: Option<String>,
    /// The intermediate check ordinal within this arm, or the final goal.
    pub check: Option<usize>,
    pub insert: usize,
    pub indent: String,
    /// Inserting lines here requires no additional closing token when true.
    pub complete: bool,
    /// Starts at an intermediate check or at the start of the final proof body.
    pub body_start: usize,
    /// Ends after the check or bare close, or before `}` if the proof is open.
    pub body_end: usize,
    pub allows: Offers,
    implicit_else: Option<String>,
}

impl Slot {
    pub fn matches(&self, goal: &Obligation) -> bool {
        self.theorem == goal.theorem && self.case == goal.case && self.check == goal.check
    }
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
        parens: 0,
        snapshot_preamble: lossless_snapshot,
        document: Document::default(),
        scalars: scalar::Scalars::default(),
    };
    specs::read_file(&mut parser)?;
    if lossless_snapshot {
        snapshots::attach(&mut parser.document, source);
        if parser.document.snapshot.is_none() {
            return Err(parser
                .pos()
                .error("snapshot requires an anonymous spec without proof lines"));
        }
    }
    parser.document.synthetic_decls = parser.scalars.declare(&mut parser.document.decls);
    crate::elaborate::prepare(&mut parser.document)?;
    parser.document.source_index.finish(source);
    Ok(parser.document)
}

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Token<'a>>,
    index: usize,
    depth: usize,
    parens: usize,
    snapshot_preamble: bool,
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
        if matches!(word, "Int" | "Real") {
            return Err(self.pos().error(format!("`{word}` is a built-in sort")));
        }
        if reserved(word) {
            return Err(self.expected(label));
        }
        self.bump();
        Ok(word.into())
    }

    fn param(&mut self) -> Result<Param, Error> {
        self.param_on(self.current().indent)
    }

    fn param_on(&mut self, indent: usize) -> Result<Param, Error> {
        self.require_continuation(indent)?;
        let name = self.declared_name("a binder name")?;
        self.require_continuation(indent)?;
        self.expect(Kind::Symbol(":"), "`:` after binder name")?;
        self.require_continuation(indent)?;
        let sort = self.sort_on(indent)?;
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
        self.depth += 1;
        let result = body(self);
        self.depth -= 1;
        result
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

/// Returns whether a word is reserved by the source grammar.
pub fn reserved(word: &str) -> bool {
    if word == scalar::DIV_REAL || caffeine_kernel::syntax::division::reserved(word) {
        return true;
    }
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
            | "axiom"
            | "spec"
            | "proof"
            | "postulate"
            | "todo"
            | "defined"
            | "by"
            | "allow"
            | "show"
            | "trigger"
            | "no_pattern"
            | "induction"
            | "match"
            | "cases"
            | "decreases"
            | "rank"
            | "with"
            | "use"
            | "arith"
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
            | "false"
            | "true"
    )
}
