//! A statement with its name and its inputs.
use super::*;

impl<'a> Reader<'a> {
    pub fn parameter(&mut self) -> Result<Parameter<'a>> {
        let span = self.here();
        let name = self.name()?;
        self.expect(":")?;
        Ok(Parameter {
            name,
            sort: self.name()?,
            span,
        })
    }

    /// A statement, and the same line by line with what is left to ask.
    pub fn spec(&mut self, start: usize) -> Result<(Spec<'a>, Text<'a>)> {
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

    /// The proofs named on the line of a function or predicate, behind `by`:
    /// what shows that its steps agree and leave nothing out. This spelling is
    /// provisional, and is read nowhere else.
    pub fn named_proofs(&mut self) -> Result<Vec<(Term<'a>, Span)>> {
        let mut named = vec![];
        if self.eat("by") {
            loop {
                let start = self.here().start;
                named.push((self.value()?, self.through(start)));
                if !self.eat(",") {
                    break;
                }
            }
        }
        Ok(named)
    }

    /// An input of a function: its type, with or without a name before it.
    pub fn input(&mut self) -> Result<Parameter<'a>> {
        if self.next() == ":" {
            return self.parameter();
        }
        let span = self.here();
        let sort = self.name()?;
        Ok(Parameter {
            name: "_",
            sort,
            span,
        })
    }

    // The first implication at minimum depth is the outermost one.
    // Strip only the parentheses enclosing the entire statement.
    fn sides(&self, first: usize, statement: &Formula, span: &Span) -> (Span, Span) {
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
