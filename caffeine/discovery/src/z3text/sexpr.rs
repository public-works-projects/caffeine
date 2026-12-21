const MAX_INPUT_BYTES: usize = 1024 * 1024;
const MAX_NESTING: usize = 128;

#[derive(Debug)]
pub(super) enum SExpr<'a> {
    Atom(&'a str),
    List(Vec<SExpr<'a>>),
}

impl<'a> SExpr<'a> {
    pub(super) fn parse(input: &'a str) -> Result<Self, String> {
        Reader::parse(input)
    }

    pub(super) fn atom(&self) -> Option<&'a str> {
        match self {
            Self::Atom(atom) => Some(atom),
            Self::List(_) => None,
        }
    }

    pub(super) fn list(&self) -> Option<&[Self]> {
        match self {
            Self::Atom(_) => None,
            Self::List(items) => Some(items),
        }
    }
}

struct Reader<'a> {
    input: &'a str,
    pos: usize,
}

impl<'a> Reader<'a> {
    fn parse(input: &'a str) -> Result<SExpr<'a>, String> {
        if input.len() > MAX_INPUT_BYTES {
            return Err("solver expression exceeds the inspection size limit".into());
        }
        let mut reader = Self { input, pos: 0 };
        let value = reader.value(0)?;
        reader.skip_trivia();
        if reader.pos != input.len() {
            return Err(reader.error("trailing input after expression"));
        }
        Ok(value)
    }

    fn peek(&self) -> Option<u8> {
        self.input.as_bytes().get(self.pos).copied()
    }

    fn skip_trivia(&mut self) {
        loop {
            match self.peek() {
                Some(byte) if byte.is_ascii_whitespace() => self.pos += 1,
                Some(b';') => {
                    while !matches!(self.peek(), None | Some(b'\n' | b'\r')) {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    fn value(&mut self, depth: usize) -> Result<SExpr<'a>, String> {
        if depth >= MAX_NESTING {
            return Err(self.error("solver expression exceeds the inspection nesting limit"));
        }
        self.skip_trivia();
        match self.peek() {
            Some(b'(') => {
                self.pos += 1;
                let mut values = Vec::new();
                loop {
                    self.skip_trivia();
                    match self.peek() {
                        Some(b')') => {
                            self.pos += 1;
                            return Ok(SExpr::List(values));
                        }
                        None => return Err(self.error("unterminated list")),
                        _ => values.push(self.value(depth + 1)?),
                    }
                }
            }
            Some(b')') => Err(self.error("unexpected closing parenthesis")),
            Some(delimiter @ (b'|' | b'"')) => self.quoted_atom(delimiter),
            Some(_) => {
                let start = self.pos;
                while let Some(byte) = self.peek() {
                    if byte.is_ascii_whitespace()
                        || matches!(byte, b'(' | b')' | b'|' | b'"' | b';')
                    {
                        break;
                    }
                    self.pos += 1;
                }
                Ok(SExpr::Atom(&self.input[start..self.pos]))
            }
            None => Err(self.error("expected an expression")),
        }
    }

    fn quoted_atom(&mut self, delimiter: u8) -> Result<SExpr<'a>, String> {
        let start = self.pos;
        self.pos += 1;
        while let Some(byte) = self.peek() {
            self.pos += 1;
            if byte != delimiter {
                continue;
            }
            // SMT-LIB string literals use a doubled quote as an escape.
            if delimiter == b'"' && self.peek() == Some(b'"') {
                self.pos += 1;
            } else {
                return Ok(SExpr::Atom(&self.input[start..self.pos]));
            }
        }
        Err(self.error("unterminated quoted token"))
    }

    fn error(&self, description: &str) -> String {
        format!("{description} at byte {}", self.pos)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_trailing_input_unclosed_forms_and_large_inputs() {
        for bad in ["", "(x", ")", "a b", "|oops", "\"oops"] {
            assert!(SExpr::parse(bad).is_err(), "{bad}");
        }
        let too_deep = format!("{}x{}", "(".repeat(MAX_NESTING), ")".repeat(MAX_NESTING));
        assert!(SExpr::parse(&too_deep).unwrap_err().contains("nesting"));
        assert!(
            SExpr::parse(&"x".repeat(MAX_INPUT_BYTES + 1))
                .unwrap_err()
                .contains("size")
        );
    }
}
