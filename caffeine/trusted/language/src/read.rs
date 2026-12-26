mod counting;
mod formula;
mod line;
pub(crate) mod number;
pub use number::is_free;
mod pass;
mod said;
mod spec;

use crate::forms::Forms;
use crate::lex::{reserved, tokens};
use crate::syntax::{Atom, Formula, Line, Parameter, Spec, Term};
use crate::types::{Name, Type, Word};
use crate::{Result, Span, fail};
pub use pass::Item;
pub use said::{Matched, Missing, Text, Under, all};
pub use spec::{Head, OfFunction};
use std::rc::Rc;

pub struct Reader<'a> {
    source: &'a str,
    // Where each line but the first starts.
    lines: Vec<usize>,
    tokens: Vec<Span>,
    index: usize,
    deepest: usize,
    // R-STEPS-32. Only declared heads take an implicit empty tuple.
    // Rank checking and rule admission remain independent of parsing.
    pub heads: std::collections::BTreeMap<&'a str, usize>,
    pub forms: Rc<Forms<'a>>,
    // The names that the headings around this place give, with their meaning.
    pub short: Vec<(&'a str, Term<'a, Word<'a>>)>,
    /// Whether they are all the names there are.
    pub strict: bool,
    written_out: usize,
    // How many `else if` stand around this place.
    chained: usize,
    // Only while a statement is read, and not a proof.
    statement: Option<Text<'a>>,
    /// Whether `Int` means the whole numbers. Not if the file declares it.
    pub whole: bool,
}

/// One form in a heading, as written.
pub struct Pattern<'a> {
    pub name: &'a str,
    pub args: Option<Vec<Self>>,
    pub span: Span,
}

impl std::fmt::Display for Pattern<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str(self.name)?;
        let args: Vec<_> = self
            .args
            .iter()
            .flatten()
            .map(ToString::to_string)
            .collect();
        match args.is_empty() {
            true => Ok(()),
            false => write!(out, "({})", args.join(", ")),
        }
    }
}

impl<'a> Reader<'a> {
    pub fn new(source: &'a str) -> Result<Self> {
        let ends = source.match_indices(['\n', '\r']);
        let ends = ends.filter(|(at, _)| !source[*at..].starts_with("\r\n"));
        let tokens = tokens(source, |_| {})?;
        let whole = number::is_free(source, &tokens);
        Ok(Self {
            source,
            lines: ends.map(|(at, _)| at + 1).collect(),
            tokens,
            whole,
            index: 0,
            deepest: 0,
            heads: Default::default(),
            forms: Rc::default(),
            short: vec![],
            strict: false,
            written_out: 0,
            chained: 0,
            statement: None,
        })
    }

    pub fn seek(&mut self, start: usize) {
        self.index = self.tokens.partition_point(|span| span.start < start);
    }

    pub fn current(&self) -> &'a str {
        &self.source[self.tokens[self.index].clone()]
    }

    pub fn here(&self) -> Span {
        self.tokens[self.index].clone()
    }

    /// From there to the end of the last word that was read, if any was.
    pub fn through(&self, start: usize) -> Span {
        let last = self.index.checked_sub(1).map(|at| self.tokens[at].end);
        start..last.map_or(start, |end| end.max(start))
    }

    /// Forget what a proof has left behind: the names that its headings give
    /// and the size of what they stand for.
    pub fn begin_proof(&mut self) {
        self.short.clear();
        self.deepest = 0;
        self.written_out = 0;
        self.chained = 0;
    }

    pub fn eat(&mut self, text: &str) -> bool {
        if self.current() != text {
            return false;
        }
        self.index += 1;
        true
    }

    pub fn expect(&mut self, text: &str) -> Result<()> {
        if self.eat(text) {
            return Ok(());
        }
        fail("invalid", self.here(), format!("Expected `{text}`"))
    }

    pub fn name(&mut self) -> Result<&'a str> {
        let text = self.current();
        if reserved(text) {
            let message = format!("Expected a name. `{text}` is a reserved word");
            return fail("invalid", self.here(), message);
        }
        if !text.starts_with(|c: char| c.is_alphabetic() || c == '_') {
            return fail("invalid", self.here(), "Expected a name");
        }
        self.index += 1;
        Ok(text)
    }

    /// A type.
    pub fn kind(&mut self) -> Result<Type<'a>> {
        Ok(Type::plain(self.name()?))
    }

    pub fn list<T>(&mut self, mut read: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        self.expect("(")?;
        let mut items = Vec::new();
        if !self.eat(")") {
            loop {
                items.push(read(self)?);
                if self.eat(")") {
                    break;
                }
                self.expect(",")?;
            }
        }
        Ok(items)
    }

    pub fn next(&self) -> &'a str {
        self.text(self.index + 1)
    }

    pub fn empty_tuple(&self) -> bool {
        self.current() == "(" && self.next() == ")"
    }

    /// The number of a line, as people count them.
    pub fn line_of(&self, offset: usize) -> usize {
        1 + self.lines.partition_point(|&start| start <= offset)
    }

    /// `decreases` is an ordinary name if something is called so.
    pub fn decreases(&mut self) -> bool {
        !self.heads.contains_key("decreases") && self.eat("decreases")
    }

    pub fn number(&mut self) -> Option<u64> {
        let number = self.current().parse().ok()?;
        self.index += 1;
        Some(number)
    }

    pub fn newline(&self) -> bool {
        self.source[self.tokens[self.index - 1].end..self.here().start].contains(['\n', '\r'])
    }

    pub fn place(&self) -> usize {
        self.index
    }

    /// Read on from this place. Gives its offset.
    pub fn go(&mut self, place: usize) -> usize {
        self.index = place;
        self.here().start
    }
}

#[cfg(test)]
mod iff_tests;
#[cfg(test)]
mod negation_tests;
