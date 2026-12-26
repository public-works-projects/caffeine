//! A statement with its name and its inputs.
use super::*;

/// What a proof is of.
pub struct Head<'a> {
    pub name: &'a str,
    pub of: Option<OfFunction<'a>>,
}

/// The function whose steps it is about, with names for its inputs.
pub struct OfFunction<'a> {
    pub total: bool,
    pub function: &'a str,
    pub inputs: Vec<(&'a str, Span)>,
}

impl<'a> Reader<'a> {
    pub fn parameter(&mut self) -> Result<Parameter<'a>> {
        let span = self.here();
        let name = self.name()?;
        self.expect(":")?;
        Ok(Parameter {
            name,
            sort: self.kind()?,
            span,
        })
    }

    /// A statement, and the same line by line with what is left to ask.
    pub fn spec(&mut self, start: usize) -> Result<(Spec<'a, Word<'a>>, Text<'a>)> {
        self.expect("spec")?;
        let name = self.name()?;
        let params = if self.current() == "(" {
            self.list(Self::parameter)?
        } else {
            Vec::new()
        };
        if matches!(self.current(), "->" | "decreases") {
            let word = self.current();
            let message = format!("Write `{word}` on the line of the `function` or `predicate`");
            return fail("invalid", self.here(), message);
        }
        if self.current() != "{" {
            return fail("invalid", self.here(), "Expected `{`");
        }
        let first = self.index + 1;
        if self.next() == "}" {
            return fail("invalid", self.here(), "This spec says nothing");
        }
        let named = self.tokens.get(first + 1);
        if self.next() == "show" || named.is_some_and(|next| &self.source[next.clone()] == ":") {
            return fail(
                "unsupported",
                self.tokens[first].clone(),
                "Write formulas in a spec. Use `implies` for a premise.",
            );
        }
        self.short.clear();
        self.chained = 0;
        self.statement = Some(Text {
            inputs: params.clone(),
            ..Text::default()
        });
        let lines = self.lines(0);
        let text = self.statement.take().expect("a statement");
        let nothing = || Formula::Not(Box::new(Formula::False));
        let statement = lines?.unwrap_or_else(nothing);
        let plain = text.tests.is_empty() && text.matched.is_empty();
        self.index -= 1;
        let statement_span = self.through(self.tokens[first].start);
        // A block has no `implies` of its own to be found.
        let (head_span, conclusion_span) = match &text.lines[..] {
            [_] if plain => self.sides(first, &statement, &statement_span),
            _ => (statement_span.clone(), statement_span.clone()),
        };
        self.index += 1;
        let spec = Spec {
            name,
            params,
            statement,
            conclusion_span,
            head_span,
            statement_span,
            span: self.through(start),
        };
        Ok((spec, text))
    }

    // The name of the proof whose first word stands here: that of a spec, or
    // `valid f` and `total f` as they are written.
    pub(super) fn proved(&self, at: usize) -> &'a str {
        match self.of_function(at) {
            true => &self.source[self.tokens[at].start..self.tokens[at + 1].end],
            false => self.text(at),
        }
    }

    // A spec can be called `valid` too. No name comes behind that of a spec.
    fn of_function(&self, at: usize) -> bool {
        let next = self.text(at + 1);
        matches!(self.text(at), "valid" | "total")
            && next.starts_with(crate::lex::word)
            && !reserved(next)
    }

    // `total f` behind `by`, with one space as in the name of its proof. On two
    // lines the first word is a name of its own.
    pub(super) fn cites_function(&self, at: usize) -> bool {
        self.of_function(at) && self.tokens[at].end + 1 == self.tokens[at + 1].start && {
            let between = &self.source[self.tokens[at].end..][..1];
            between == " "
        }
    }

    /// The name of the proof that begins at this place.
    pub fn proof_at(&self, place: usize) -> &'a str {
        self.proved(place + 1)
    }

    /// Whether a proof about the steps of a function stands behind this word.
    pub fn at_function_proof(&self) -> bool {
        self.of_function(self.index + 1)
    }

    /// What stands behind `proof`: the name of a spec, or `valid f(a, b)` for
    /// what shows that the steps of f agree, or `total f(a, b)` for what shows
    /// that they leave nothing out.
    pub fn proof_head(&mut self) -> Result<Head<'a>> {
        let (at, start) = (self.index, self.here().start);
        if !self.of_function(at) {
            let (name, of) = (self.name()?, None);
            return Ok(Head { name, of });
        }
        let (name, word) = (self.proved(at), self.current());
        self.index += 1;
        let function = self.name()?;
        if name != format!("{word} {function}") {
            let message = format!("Write `proof {word} {function}` with one space between them");
            return fail("invalid", self.through(start), message);
        }
        let inputs = match self.current() {
            "(" => self.list(|p| {
                let span = p.here();
                Ok((p.name()?, span))
            })?,
            _ => vec![],
        };
        let of = Some(OfFunction {
            total: word == "total",
            function,
            inputs,
        });
        Ok(Head { name, of })
    }

    /// An input of a function: its type, with or without a name before it.
    pub fn input(&mut self) -> Result<Parameter<'a>> {
        if self.next() == ":" {
            return self.parameter();
        }
        let span = self.here();
        let sort = self.kind()?;
        Ok(Parameter {
            name: "_",
            sort,
            span,
        })
    }

    // The first implication at minimum depth is the outermost one.
    // Strip only the parentheses enclosing the entire statement.
    fn sides(&self, first: usize, statement: &Formula<Word>, span: &Span) -> (Span, Span) {
        if !matches!(statement, Formula::Implies(..)) || statement.lem_pivot().is_some() {
            return (span.clone(), span.clone());
        }
        let tokens = &self.tokens[first..self.index];
        let mut depth = 0;
        let mut best = (usize::MAX, 0);
        for (i, t) in tokens.iter().enumerate() {
            match &self.source[t.clone()] {
                "(" => depth += 1,
                ")" => depth -= 1,
                "implies" if depth < best.0 => best = (depth, i),
                _ => {}
            }
        }
        let (outer, i) = best;
        if i == 0 {
            return (span.clone(), span.clone());
        }
        (
            tokens[outer].start..tokens[i - 1].end,
            tokens[i + 1].start..tokens[tokens.len() - 1 - outer].end,
        )
    }
}
