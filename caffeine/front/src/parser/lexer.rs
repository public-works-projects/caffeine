use caffeine_kernel::syntax::{Error, Pos};
use std::{iter::Peekable, str::CharIndices};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind<'a> {
    Word(&'a str),
    Number(&'a str),
    AttributeValue(&'a str),
    Symbol(&'static str),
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

pub(super) fn lex(source: &str) -> Result<Vec<Token<'_>>, Error> {
    let mut scanner = Scanner {
        source,
        chars: source.char_indices().peekable(),
        pos: Pos { line: 1, column: 1 },
        indent: None,
    };
    let mut tokens = Vec::new();
    while let Some(token) = scanner.token()? {
        tokens.push(token);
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
    fn token(&mut self) -> Result<Option<Token<'a>>, Error> {
        while let Some((start, ch)) = self.chars.next() {
            match ch {
                '\n' | '\r' => self.newline(ch),
                ch if ch.is_whitespace() => self.pos.column += 1,
                '/' if self.take('/') => self.comment(),
                _ => {
                    let kind = self.kind(start, ch)?;
                    let end = self.end();
                    let pos = self.pos;
                    let indent = *self.indent.get_or_insert(pos.column - 1);
                    self.pos.column += self.source[start..end].chars().count();
                    return Ok(Some(Token {
                        kind,
                        start,
                        end,
                        pos,
                        indent,
                    }));
                }
            }
        }
        Ok(None)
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
        self.pos.column += 2;
        while self
            .chars
            .next_if(|&(_, ch)| ch != '\n' && ch != '\r')
            .is_some()
        {
            self.pos.column += 1;
        }
    }

    fn take(&mut self, target: char) -> bool {
        self.chars.next_if(|&(_, ch)| ch == target).is_some()
    }

    fn end(&mut self) -> usize {
        self.chars.peek().map_or(self.source.len(), |&(i, _)| i)
    }

    fn kind(&mut self, start: usize, ch: char) -> Result<Kind<'a>, Error> {
        use Kind::Symbol;
        Ok(match ch {
            '(' => Symbol("("),
            ')' => Symbol(")"),
            '{' => Symbol("{"),
            '}' => Symbol("}"),
            ',' => Symbol(","),
            ':' => Symbol(":"),
            '.' => Symbol("."),
            '|' => Symbol("|"),
            '=' => Symbol("="),
            '+' => Symbol("+"),
            '*' => Symbol("*"),
            '@' => Symbol("@"),
            '!' if self.take('=') => Symbol("!="),
            '<' if self.take('=') => Symbol("<="),
            '>' if self.take('=') => Symbol(">="),
            '<' => Symbol("<"),
            '>' => Symbol(">"),
            '-' if self.take('>') => Symbol("->"),
            '-' if self
                .chars
                .peek()
                .is_some_and(|&(_, ch)| ch.is_ascii_digit()) =>
            {
                self.number(start)
            }
            ch if ch.is_ascii_digit() => self.number(start),
            '#' => Kind::AttributeValue(self.word(start)),
            '"' => Kind::AttributeValue(self.quoted(start)?),
            ch if ch.is_alphabetic() || ch == '_' => Kind::Word(self.word(start)),
            ch => return Err(self.pos.error(format!("unexpected character {ch:?}"))),
        })
    }

    fn number(&mut self, start: usize) -> Kind<'a> {
        while self.chars.next_if(|&(_, ch)| ch.is_ascii_digit()).is_some() {}
        Kind::Number(&self.source[start..self.end()])
    }

    fn word(&mut self, start: usize) -> &'a str {
        while self
            .chars
            .next_if(|&(_, ch)| ch.is_alphanumeric() || matches!(ch, '_' | '!'))
            .is_some()
        {}
        &self.source[start..self.end()]
    }

    fn quoted(&mut self, start: usize) -> Result<&'a str, Error> {
        let mut escaped = false;
        for (_, ch) in self.chars.by_ref() {
            if matches!(ch, '\r' | '\n') {
                break;
            }
            if ch == '"' && !escaped {
                return Ok(&self.source[start..self.end()]);
            }
            escaped = ch == '\\' && !escaped;
        }
        Err(self.pos.error("unterminated quoted annotation"))
    }
}
