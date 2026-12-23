use super::super::{Binder, name, word::Width};
use caffeine_rational::Budget;

pub(super) struct Tokens<'a> {
    values: Vec<&'a str>,
    index: usize,
    pub(super) depth: usize,
    pub(super) operators: usize,
    pub(super) rational: Budget,
}

impl<'a> Tokens<'a> {
    pub(super) fn read(mut input: &'a str) -> Result<Self, String> {
        let mut values = Vec::new();
        loop {
            input = input.trim_start();
            let Some(first) = input.chars().next() else {
                break;
            };
            let end = token_length(input, first)?;
            let (token, tail) = input.split_at(end);
            values.push(token);
            input = tail;
        }
        Ok(Self {
            values,
            index: 0,
            depth: 0,
            operators: 0,
            rational: Budget::new(1_000_000),
        })
    }

    pub(super) fn next(&mut self) -> Result<&'a str, String> {
        let token = self.peek().ok_or("unexpected end of snapshot expression")?;
        self.index += 1;
        Ok(token)
    }

    pub(super) fn peek(&self) -> Option<&'a str> {
        self.values.get(self.index).copied()
    }

    pub(super) fn eat(&mut self, expected: &str) -> bool {
        if self.peek() == Some(expected) {
            self.index += 1;
            true
        } else {
            false
        }
    }

    pub(super) fn need(&mut self, expected: &str) -> Result<(), String> {
        if self.eat(expected) {
            Ok(())
        } else {
            Err(format!(
                "expected '{expected}' in snapshot, found {:?}",
                self.peek()
            ))
        }
    }

    pub(super) fn name(&mut self) -> Result<&'a str, String> {
        let token = self.next()?;
        if name(token) {
            Ok(token)
        } else {
            Err(format!("invalid snapshot name '{token}'"))
        }
    }

    pub(super) fn finish(&self) -> Result<(), String> {
        match self.peek() {
            None => Ok(()),
            Some(token) => Err(format!("unexpected trailing snapshot token '{token}'")),
        }
    }

    pub(super) fn binders(&mut self) -> Result<Vec<Binder>, String> {
        let mut out = Vec::new();
        loop {
            let name = self.name()?.to_owned();
            self.need(":")?;
            out.push(Binder {
                name,
                sort: self.sort()?,
            });
            if !self.eat(",") {
                return Ok(out);
            }
        }
    }

    fn sort(&mut self) -> Result<String, String> {
        if self.eat("Word") {
            self.need("[")?;
            let width = Width::parse(self.next()?)?;
            self.need("]")?;
            Ok(width.source_sort())
        } else {
            Ok(self.name()?.to_owned())
        }
    }

    pub(super) fn empty_parentheses(&mut self) -> bool {
        if self.values.get(self.index..self.index + 2) == Some(&["(", ")"]) {
            self.index += 2;
            true
        } else {
            false
        }
    }
}

fn token_length(text: &str, first: char) -> Result<usize, String> {
    let tail = &text[first.len_utf8()..];
    if first == '_' || first.is_alphabetic() {
        return Ok(
            first.len_utf8() + prefix_length(tail, |c| c == '_' || c == '!' || c.is_alphanumeric())
        );
    }
    if first == '#' && tail.starts_with(|c: char| c.is_ascii_digit()) {
        return Ok(1 + prefix_length(tail, |c| c.is_ascii_digit()));
    }
    if first.is_ascii_digit() || (first == '-' && tail.starts_with(|c: char| c.is_ascii_digit())) {
        let digits = 1 + prefix_length(tail, |c| c.is_ascii_digit());
        if let Some(rest) = text[digits..].strip_prefix('.')
            && rest.as_bytes().first().is_some_and(u8::is_ascii_digit)
        {
            return Ok(digits + 1 + prefix_length(rest, |c| c.is_ascii_digit()));
        }
        return Ok(digits);
    }
    if text.starts_with("!=") || text.starts_with("<=") || text.starts_with(">=") {
        return Ok(2);
    }
    if first == '"' {
        let mut escaped = false;
        for (offset, ch) in tail.char_indices() {
            if ch == '"' && !escaped {
                return Ok(offset + 2);
            }
            escaped = ch == '\\' && !escaped;
        }
        return Err("unterminated snapshot metadata string".into());
    }
    if "(){}[]:,=@.+<>*/".contains(first) {
        return Ok(1);
    }
    Err(format!("invalid snapshot token beginning with '{first}'"))
}

fn prefix_length(text: &str, valid: impl Fn(char) -> bool) -> usize {
    text.char_indices()
        .find(|(_, c)| !valid(*c))
        .map_or(text.len(), |(index, _)| index)
}
