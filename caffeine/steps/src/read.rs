use crate::lex::{reserved, tokens};
use crate::syntax::{Atom, Formula, Line, Parameter, Spec, Term};
use crate::{Result, Span, fail};

pub(crate) struct Reader<'a> {
    source: &'a str,
    tokens: Vec<Span>,
    index: usize,
}

impl<'a> Reader<'a> {
    pub fn new(source: &'a str) -> Result<Self> {
        Ok(Self {
            source,
            tokens: tokens(source, |_| {})?,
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

    fn atom(&mut self) -> Result<Atom<'a>> {
        let left = self.term(0)?;
        if self.eat("=") {
            Ok(Atom::Equal(left, self.term(0)?))
        } else {
            Ok(Atom::Predicate(left))
        }
    }

    // Return the beginning of the consequent as well, for Studio's goal span.
    fn formula(&mut self, depth: usize) -> Result<(Formula<'a>, usize)> {
        if depth >= 40 {
            return fail(
                "unsupported",
                self.here(),
                "Steps implication nesting limit exceeded",
            );
        }
        let start = self.here().start;
        let head = self.atom()?;
        if !self.eat("implies") {
            return Ok((Formula::Atomic(head), start));
        }
        let at = self.here().start;
        let tail = if self.eat("(") {
            let (nested, _) = self.formula(depth + 1)?;
            self.expect(")")?;
            nested
        } else {
            Formula::Atomic(self.atom()?)
        };
        if self.current() == "implies" {
            return fail(
                "unsupported",
                self.here(),
                "Put parentheses around the remaining implication",
            );
        }
        Ok((Formula::Implies(head, Box::new(tail)), at))
    }

    fn parameter(&mut self) -> Result<Parameter<'a>> {
        let span = self.here();
        let name = self.name()?;
        self.expect(":")?;
        Ok(Parameter {
            name,
            sort: self.name()?,
            span,
        })
    }

    pub fn spec(&mut self, start: usize) -> Result<Spec<'a>> {
        self.expect("spec")?;
        let name = self.name()?;
        let params = if self.current() == "(" {
            self.list(Self::parameter)?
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
        let formula = self.here().start;
        let (statement, conclusion_start) = self.formula(0)?;
        if self.current() != "}" {
            return fail(
                "unsupported",
                self.here(),
                "Steps expects one formula with atomic conditions",
            );
        }
        let statement_span = self.through(formula);
        self.expect("}")?;
        Ok(Spec {
            name,
            params,
            statement,
            conclusion_span: conclusion_start..statement_span.end,
            statement_span,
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
                Line::Assume(self.atom()?)
            }
            "use" | "allow" | "show" | "arith" | "match" | "cases" | "if" | "induction" => {
                return fail(
                    "unsupported",
                    self.here(),
                    "Steps expects `assume F`, `F by rule(args)`, `t = t by refl`, `F by s = t` or `close`",
                );
            }
            _ => {
                let (written, _) = self.formula(0)?;
                self.expect("by")?;
                let reason = self.atom()?;
                if self.current() == "implies" {
                    return fail(
                        "unsupported",
                        self.here(),
                        "Steps cannot yet cite a local implication",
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
