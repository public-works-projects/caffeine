//! A tolerant scanner for highlighting.
//!
//! It recognises the lexical classes of `caffeine_front`'s lexer, which is
//! private to that crate, stops at nothing, and keeps comments. Lines and
//! columns are zero-based; columns and lengths count Unicode scalar values.

use std::{iter::Peekable, str::CharIndices};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Word,
    Number,
    /// `#name` or a quoted annotation value.
    Attribute,
    Comment,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lexeme<'a> {
    pub class: Class,
    pub text: &'a str,
    pub line: usize,
    pub column: usize,
    pub length: usize,
}

pub fn lex(source: &str) -> Vec<Lexeme<'_>> {
    let mut scanner = Scanner {
        source,
        chars: source.char_indices().peekable(),
        line: 0,
        column: 0,
        lexemes: Vec::new(),
    };
    while let Some((start, ch)) = scanner.chars.next() {
        scanner.step(start, ch);
    }
    scanner.lexemes
}

struct Scanner<'a> {
    source: &'a str,
    chars: Peekable<CharIndices<'a>>,
    line: usize,
    column: usize,
    lexemes: Vec<Lexeme<'a>>,
}

fn word_part(ch: char) -> bool {
    ch.is_alphanumeric() || matches!(ch, '_' | '!')
}

fn line_end(ch: char) -> bool {
    matches!(ch, '\n' | '\r')
}

impl<'a> Scanner<'a> {
    fn step(&mut self, start: usize, ch: char) {
        match ch {
            '\n' | '\r' => {
                if ch == '\r' {
                    self.chars.next_if(|&(_, next)| next == '\n');
                }
                self.line += 1;
                self.column = 0;
            }
            '/' if self.next_is(|next| next == '/') => {
                self.take_while(|next| !line_end(next));
                self.push(Class::Comment, start);
            }
            '"' => {
                self.quoted();
                self.push(Class::Attribute, start);
            }
            '#' => {
                self.take_while(word_part);
                self.push(Class::Attribute, start);
            }
            '-' if self.next_is(|next| next.is_ascii_digit()) => self.number(start),
            ch if ch.is_ascii_digit() => self.number(start),
            ch if ch.is_alphabetic() || ch == '_' => {
                self.take_while(word_part);
                self.push(Class::Word, start);
            }
            // Whitespace, symbols and characters the language does not know.
            _ => self.column += 1,
        }
    }

    fn next_is(&mut self, test: impl Fn(char) -> bool) -> bool {
        self.chars.peek().is_some_and(|&(_, next)| test(next))
    }

    fn take_while(&mut self, test: impl Fn(char) -> bool) {
        while self.chars.next_if(|&(_, next)| test(next)).is_some() {}
    }

    fn number(&mut self, start: usize) {
        self.take_while(|next| next.is_ascii_digit());
        self.push(Class::Number, start);
    }

    /// Consume up to the closing quote, or to the end of the line without one.
    fn quoted(&mut self) {
        let mut escaped = false;
        while let Some((_, ch)) = self.chars.next_if(|&(_, next)| !line_end(next)) {
            if ch == '"' && !escaped {
                return;
            }
            escaped = ch == '\\' && !escaped;
        }
    }

    fn push(&mut self, class: Class, start: usize) {
        let end = self.chars.peek().map_or(self.source.len(), |&(at, _)| at);
        let text = &self.source[start..end];
        let length = text.chars().count();
        self.lexemes.push(Lexeme {
            class,
            text,
            line: self.line,
            column: self.column,
            length,
        });
        self.column += length;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seen(source: &str) -> Vec<(Class, &str, usize, usize, usize)> {
        lex(source)
            .into_iter()
            .map(|l| (l.class, l.text, l.line, l.column, l.length))
            .collect()
    }

    #[test]
    fn columns_count_scalar_values_not_utf16_units() {
        // U+1D538 is one scalar value, two UTF-16 units and four bytes.
        assert_eq!(
            seen("// 𝔸 é\nsort Ä1 -2 $ x"),
            vec![
                (Class::Comment, "// 𝔸 é", 0, 0, 6),
                (Class::Word, "sort", 1, 0, 4),
                (Class::Word, "Ä1", 1, 5, 2),
                (Class::Number, "-2", 1, 8, 2),
                (Class::Word, "x", 1, 13, 1),
            ]
        );
    }

    #[test]
    fn annotations_and_line_endings() {
        assert_eq!(
            seen("#q \"a\\\"b\" \"open\r\nf! // c"),
            vec![
                (Class::Attribute, "#q", 0, 0, 2),
                (Class::Attribute, "\"a\\\"b\"", 0, 3, 6),
                (Class::Attribute, "\"open", 0, 10, 5),
                (Class::Word, "f!", 1, 0, 2),
                (Class::Comment, "// c", 1, 3, 4),
            ]
        );
    }
}
