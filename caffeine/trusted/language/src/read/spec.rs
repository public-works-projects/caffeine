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
                "Write one formula in a spec. Use `implies` for a premise.",
            );
        }
        let formula = self.here().start;
        let first = self.index;
        let statement = self.formula(0)?;
        if self.current().is_empty() || self.begins(self.index) {
            self.expect("}")?;
        }
        if self.current() != "}" {
            return fail("unsupported", self.here(), "Caffeine expects one formula");
        }
        let statement_span = self.through(formula);
        let (head_span, conclusion_span) = self.sides(first, &statement, &statement_span);
        self.expect("}")?;
        Ok(Spec {
            name,
            params,
            statement,
            conclusion_span,
            head_span,
            statement_span,
            span: self.through(start),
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
        (
            tokens[outer].start..tokens[i - 1].end,
            tokens[i + 1].start..tokens[tokens.len() - 1 - outer].end,
        )
    }
}
