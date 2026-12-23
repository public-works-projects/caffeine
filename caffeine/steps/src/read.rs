use crate::syntax::{Line, Spec, Term};
use crate::{Result, Span, fail};

pub(crate) struct Reader<'a> {
    source: &'a str,
    tokens: Vec<Span>,
    index: usize,
}

fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn reserved(text: &str) -> bool {
    matches!(
        text,
        "sort"
            | "predicate"
            | "function"
            | "spec"
            | "postulate"
            | "proof"
            | "assume"
            | "implies"
            | "close"
            | "by"
            | "todo"
            | "show"
            | "use"
            | "allow"
            | "and"
            | "or"
            | "not"
            | "forall"
            | "exists"
            | "true"
            | "false"
            | "if"
            | "else"
    )
}

fn tokens(source: &str) -> Result<Vec<Span>> {
    if source.len() > crate::MAX_SOURCE_BYTES {
        return fail("unsupported", 0..0, "Steps accepts at most 65536 bytes");
    }
    let mut tokens = Vec::new();
    let mut chars = source.char_indices().peekable();
    while let Some((start, c)) = chars.next() {
        if c.is_whitespace() {
            continue;
        }
        if source[start..].starts_with("//") {
            while chars.next_if(|(_, c)| !matches!(c, '\n' | '\r')).is_some() {}
            continue;
        }
        if word(c) {
            while chars.next_if(|(_, c)| word(*c)).is_some() {}
        } else if source[start..].starts_with("->") {
            chars.next();
        }
        let end = chars.peek().map_or(source.len(), |(next, _)| *next);
        if tokens.len() >= 8192 || end - start > 128 {
            return fail(
                "unsupported",
                start..end,
                "Steps token or name limit exceeded",
            );
        }
        tokens.push(start..end);
    }
    tokens.push(source.len()..source.len());
    Ok(tokens)
}

impl<'a> Reader<'a> {
    pub fn new(source: &'a str) -> Result<Self> {
        Ok(Self {
            source,
            tokens: tokens(source)?,
            index: 0,
        })
    }

    pub fn current(&self) -> &'a str {
        &self.source[self.tokens[self.index].clone()]
    }

    pub fn here(&self) -> Span {
        self.tokens[self.index].clone()
    }

    pub fn through(&self, start: usize) -> Span {
        start..self.tokens[self.index - 1].end
    }

    pub fn proof_end(&self) -> usize {
        self.tokens[self.index..]
            .iter()
            .find(|span| &self.source[(*span).clone()] == "}")
            .map_or(self.source.len(), |span| span.end)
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
        if reserved(text) || !text.starts_with(|c: char| c.is_alphabetic() || c == '_') {
            return fail("invalid", self.here(), "Expected a name");
        }
        self.index += 1;
        Ok(text)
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

    fn term(&mut self, depth: usize) -> Result<Term<'a>> {
        if matches!(
            self.current(),
            "not" | "forall" | "exists" | "true" | "false" | "if"
        ) {
            return fail(
                "unsupported",
                self.here(),
                format!("Steps does not yet support `{}` here", self.current()),
            );
        }
        if depth >= 40 {
            return fail(
                "unsupported",
                self.here(),
                "Steps term nesting limit exceeded",
            );
        }
        let name = self.name()?;
        let args = if self.current() == "(" {
            Some(self.list(|p| p.term(depth + 1))?)
        } else {
            None
        };
        Ok(Term { name, args })
    }

    pub fn spec(&mut self, start: usize) -> Result<Spec<'a>> {
        self.expect("spec")?;
        let name = self.name()?;
        let params = if self.current() == "(" {
            self.list(|p| {
                let local = p.name()?;
                p.expect(":")?;
                Ok((local, p.name()?))
            })?
        } else {
            Vec::new()
        };
        self.expect("{")?;
        if self.current() == "show"
            || self
                .tokens
                .get(self.index + 1)
                .is_some_and(|next| &self.source[next.clone()] == ":")
        {
            return fail(
                "unsupported",
                self.here(),
                "Write one formula in a Steps spec. Use `implies` for a premise.",
            );
        }
        let first = self.term(0)?;
        let (premise, conclusion) = if self.eat("implies") {
            (Some(first), self.term(0)?)
        } else {
            (None, first)
        };
        if self.current() != "}" {
            return fail(
                "unsupported",
                self.here(),
                "Steps expects one atom or one implication between atoms",
            );
        }
        self.expect("}")?;
        Ok(Spec {
            name,
            params,
            premise,
            conclusion,
            span: self.through(start),
        })
    }

    pub fn newline(&self) -> bool {
        self.source[self.tokens[self.index - 1].end..self.here().start].contains(['\n', '\r'])
    }

    pub fn line(&mut self) -> Result<Line<'a>> {
        let line = match self.current() {
            "close" => {
                self.expect("close")?;
                Line::Close
            }
            "assume" => {
                self.expect("assume")?;
                Line::Assume(self.term(0)?)
            }
            "use" | "allow" | "show" | "arith" | "match" | "cases" | "if" | "induction" => {
                return fail(
                    "unsupported",
                    self.here(),
                    "Steps expects `assume F`, `F by rule(args)` or `close`",
                );
            }
            _ => {
                let written = self.term(0)?;
                self.expect("by")?;
                let reason = self.term(0)?;
                if self.current() == "=" {
                    return fail(
                        "unsupported",
                        self.here(),
                        "Steps does not yet support substitution of equals",
                    );
                }
                Line::By(written, reason)
            }
        };
        if !matches!(self.current(), "" | "}") && !self.newline() {
            return fail("invalid", self.here(), "Expected the end of a proof line");
        }
        Ok(line)
    }
}
