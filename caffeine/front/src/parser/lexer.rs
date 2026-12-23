use caffeine_kernel::syntax::{Error, Pos};
use std::{iter::Peekable, str::CharIndices};

#[cfg(test)]
mod tests;

/// The lexical class of a source fragment, before parsing or name resolution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LexemeKind {
    Name,
    Number,
    Symbol,
    Attribute,
    Comment,
    Invalid,
}

/// A single-line source fragment. `start..end` is its UTF-8 byte range.
/// Line and column are zero-based. Column and length count Unicode scalars.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lexeme<'a> {
    pub kind: LexemeKind,
    pub text: &'a str,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub column: usize,
    pub length: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind<'a> {
    Word(&'a str),
    Number(&'a str),
    RealNumber(&'a str),
    AttributeValue(&'a str),
    Symbol(&'static str),
    Comment,
    Invalid(char),
    UnterminatedQuote,
    End,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Token<'a> {
    pub(super) kind: Kind<'a>,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) pos: Pos,
    pub(super) indent: usize,
}

impl<'a> Token<'a> {
    pub(super) fn text(self, source: &'a str) -> &'a str {
        &source[self.start..self.end]
    }
}

/// Tokenizes source for editors, retaining comments and invalid fragments.
/// Whitespace is omitted. LF, CRLF and CR end a line and any unterminated quote.
pub fn tokenize(source: &str) -> Vec<Lexeme<'_>> {
    let mut scanner = Scanner::new(source);
    let mut lexemes = Vec::new();
    while let Some((token, length)) = scanner.token() {
        let kind = match token.kind {
            Kind::Word(_) => LexemeKind::Name,
            Kind::Number(_) | Kind::RealNumber(_) => LexemeKind::Number,
            Kind::Symbol(_) => LexemeKind::Symbol,
            Kind::AttributeValue(_) => LexemeKind::Attribute,
            Kind::Comment => LexemeKind::Comment,
            Kind::Invalid(_) | Kind::UnterminatedQuote => LexemeKind::Invalid,
            Kind::End => unreachable!("only the parser needs an end token"),
        };
        lexemes.push(Lexeme {
            kind,
            text: token.text(source),
            start: token.start,
            end: token.end,
            line: token.pos.line - 1,
            column: token.pos.column - 1,
            length,
        });
    }
    lexemes
}

/// Locate a one-based diagnostic without materializing a second token array.
pub(crate) fn token_range(source: &str, pos: Pos) -> Option<std::ops::Range<usize>> {
    let mut scanner = Scanner::new(source);
    while let Some((token, _)) = scanner.token() {
        if token.pos == pos {
            return Some(token.start..token.end);
        }
    }
    (scanner.pos == pos).then_some(source.len()..source.len())
}

pub(super) fn lex(source: &str) -> Result<Vec<Token<'_>>, Error> {
    let mut scanner = Scanner::new(source);
    let mut tokens = Vec::new();
    while let Some((token, _)) = scanner.token() {
        match token.kind {
            Kind::Comment => (),
            Kind::Invalid(ch) => {
                return Err(token.pos.error(format!("unexpected character {ch:?}")));
            }
            Kind::Symbol("/") => {
                return Err(token.pos.error(
                    "slash division and fraction literals are retired; use divReal(a, b) with Real operands",
                ));
            }
            Kind::UnterminatedQuote => {
                return Err(token.pos.error("unterminated quoted annotation"));
            }
            _ => tokens.push(token),
        }
    }
    tokens.push(Token {
        kind: Kind::End,
        start: source.len(),
        end: source.len(),
        pos: scanner.pos,
        indent: scanner.indent.unwrap_or(0),
    });
    Ok(tokens)
}

struct Scanner<'a> {
    source: &'a str,
    chars: Peekable<CharIndices<'a>>,
    pos: Pos,
    indent: Option<usize>,
}

impl<'a> Scanner<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            chars: source.char_indices().peekable(),
            pos: Pos { line: 1, column: 1 },
            indent: None,
        }
    }

    fn token(&mut self) -> Option<(Token<'a>, usize)> {
        while let Some((start, ch)) = self.chars.next() {
            let kind = match ch {
                '\n' | '\r' => {
                    self.newline(ch);
                    continue;
                }
                ch if ch.is_whitespace() => {
                    self.pos.column += 1;
                    continue;
                }
                '/' if self.take('/') => {
                    self.comment();
                    Kind::Comment
                }
                _ => self.kind(start, ch),
            };
            let end = self.end();
            let pos = self.pos;
            if kind != Kind::Comment && self.indent.is_none() {
                self.indent = Some(pos.column - 1);
            }
            let indent = self.indent.unwrap_or(0);
            let length = self.source[start..end].chars().count();
            self.pos.column += length;
            return Some((
                Token {
                    kind,
                    start,
                    end,
                    pos,
                    indent,
                },
                length,
            ));
        }
        None
    }

    fn newline(&mut self, ch: char) {
        if ch == '\r' {
            self.take('\n');
        }
        self.pos.line += 1;
        self.pos.column = 1;
        self.indent = None;
    }

    fn comment(&mut self) {
        while self
            .chars
            .next_if(|&(_, ch)| ch != '\n' && ch != '\r')
            .is_some()
        {}
    }

    fn take(&mut self, target: char) -> bool {
        self.chars.next_if(|&(_, ch)| ch == target).is_some()
    }

    fn end(&mut self) -> usize {
        self.chars.peek().map_or(self.source.len(), |&(i, _)| i)
    }

    fn kind(&mut self, start: usize, ch: char) -> Kind<'a> {
        use Kind::Symbol;
        match ch {
            '(' => Symbol("("),
            ')' => Symbol(")"),
            '[' => Symbol("["),
            ']' => Symbol("]"),
            '{' => Symbol("{"),
            '}' => Symbol("}"),
            ',' => Symbol(","),
            ':' => Symbol(":"),
            '.' => Symbol("."),
            '|' => Symbol("|"),
            '=' => Symbol("="),
            '+' => Symbol("+"),
            '*' => Symbol("*"),
            '/' => Symbol("/"),
            '@' => Symbol("@"),
            '!' if self.take('=') => Symbol("!="),
            '<' if self.take('=') => Symbol("<="),
            '>' if self.take('=') => Symbol(">="),
            '<' => Symbol("<"),
            '>' => Symbol(">"),
            '-' if self.take('>') => Symbol("->"),
            '-' => Symbol("-"),
            ch if ch.is_ascii_digit() => self.number(start),
            '#' => Kind::AttributeValue(self.word(start)),
            '"' => self.quoted(start),
            ch if ch.is_alphabetic() || ch == '_' => Kind::Word(self.word(start)),
            ch => Kind::Invalid(ch),
        }
    }

    fn number(&mut self, start: usize) -> Kind<'a> {
        self.digits();
        let tail = &self.source.as_bytes()[self.end()..];
        if let [b'.', digit, ..] = tail
            && digit.is_ascii_digit()
        {
            self.chars.next();
            self.digits();
            return Kind::RealNumber(&self.source[start..self.end()]);
        }
        Kind::Number(&self.source[start..self.end()])
    }

    fn digits(&mut self) {
        while self.chars.next_if(|&(_, ch)| ch.is_ascii_digit()).is_some() {}
    }

    fn word(&mut self, start: usize) -> &'a str {
        while self
            .chars
            .next_if(|&(_, ch)| ch.is_alphanumeric() || matches!(ch, '_' | '!'))
            .is_some()
        {}
        &self.source[start..self.end()]
    }

    fn quoted(&mut self, start: usize) -> Kind<'a> {
        let mut escaped = false;
        while let Some((_, ch)) = self.chars.next_if(|&(_, ch)| ch != '\r' && ch != '\n') {
            if ch == '"' && !escaped {
                return Kind::AttributeValue(&self.source[start..self.end()]);
            }
            escaped = ch == '\\' && !escaped;
        }
        Kind::UnterminatedQuote
    }
}
