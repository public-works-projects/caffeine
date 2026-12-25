use crate::lex::{reserved, tokens};
use crate::syntax::{Atom, Formula, Line, Parameter, Spec, Term};
use crate::{Result, Span, fail};

pub(crate) struct Reader<'a> {
    source: &'a str,
    tokens: Vec<Span>,
    index: usize,
    deepest: usize,
    // R-STEPS-32. Only declared heads take an implicit empty tuple.
    // Rank checking and rule admission remain independent of parsing.
    pub heads: std::collections::BTreeMap<&'a str, usize>,
}

impl<'a> Reader<'a> {
    pub fn new(source: &'a str) -> Result<Self> {
        Ok(Self {
            source,
            tokens: tokens(source, |_| {})?,
            index: 0,
            deepest: 0,
            heads: Default::default(),
        })
    }

    pub fn seek(&mut self, start: usize) {
        self.index = self.tokens.partition_point(|span| span.start < start);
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
        let mut depth = 0;
        for span in &self.tokens[self.index..] {
            match &self.source[span.clone()] {
                "{" => depth += 1,
                "}" if depth == 0 => return span.end,
                "}" => depth -= 1,
                _ => {}
            }
        }
        self.source.len()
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

    pub fn next(&self) -> &'a str {
        &self.source[self.tokens[self.index + 1].clone()]
    }

    pub fn empty_tuple(&self) -> bool {
        self.current() == "(" && &self.source[self.tokens[self.index + 1].clone()] == ")"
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
        let rank = self.heads.get(name).copied();
        // A grouped claim on the following line can follow a bare call.
        let next_claim = rank.is_none_or(|n| n == 0)
            && self.current() == "("
            && self.newline()
            && !self.empty_tuple();
        let args = if self.current() == "(" && !next_claim {
            Some(self.list(|p| p.term(depth + 1))?)
        } else if rank.is_some() {
            Some(vec![])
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

    fn conjunction(&mut self, depth: usize) -> Result<Formula<'a>> {
        let mut parts = vec![];
        loop {
            // Keep authored groups for equivalence replacement. Conjunction
            // elimination alone asks for a flat view through Formula::parts.
            parts.push(self.primary(depth)?);
            if !self.eat("and") {
                break;
            }
        }
        Ok(if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            Formula::And(parts)
        })
    }

    fn primary(&mut self, depth: usize) -> Result<Formula<'a>> {
        self.deepest = self.deepest.max(depth);
        if depth >= 40 {
            return fail(
                "unsupported",
                self.here(),
                "Steps formula nesting limit exceeded",
            );
        }
        if self.eat("not") {
            return Ok(Formula::Not(Box::new(self.primary(depth + 1)?)));
        }
        if self.eat("false") {
            return Ok(Formula::False);
        }
        if self.eat("(") {
            let part = self.formula(depth + 1)?;
            self.expect(")")?;
            return Ok(part);
        }
        if self.eat("iff") {
            self.expect("(")?;
            let left = self.formula(depth + 1)?;
            self.expect(",")?;
            let right = self.formula(depth + 1)?;
            self.expect(")")?;
            return Ok(Formula::Iff(Box::new(left), Box::new(right)));
        }
        Ok(Formula::Atomic(self.atom()?))
    }

    fn disjunction(&mut self, depth: usize) -> Result<Formula<'a>> {
        let first = self.conjunction(depth)?;
        if !self.eat("or") {
            return Ok(first);
        }
        let mut parts = vec![first];
        loop {
            parts.push(self.conjunction(depth)?);
            if !self.eat("or") {
                break;
            }
        }
        Ok(Formula::Or(parts))
    }

    // R-STEPS-17/21. Implication associates to the right, below "or".
    // Keep mixed or repeated infix equivalences explicitly grouped.
    pub fn formula(&mut self, depth: usize) -> Result<Formula<'a>> {
        let mut tail = self.disjunction(depth)?;
        if self.eat("iff") {
            let right = self.disjunction(depth)?;
            self.end_relation()?;
            return Ok(Formula::Iff(Box::new(tail), Box::new(right)));
        }
        let mut heads = Vec::new();
        while self.eat("implies") {
            let from = self.here().start;
            let next = self.next_operand(depth + heads.len(), from)?;
            heads.push(tail);
            tail = next;
        }
        self.end_relation()?;
        for head in heads.into_iter().rev() {
            tail = Formula::Implies(Box::new(head), Box::new(tail));
        }
        Ok(tail)
    }

    // Only another arrow tells us this operand is the head of a
    // grouped tail. Account for its surrounding group without reparsing.
    fn next_operand(&mut self, depth: usize, from: usize) -> Result<Formula<'a>> {
        let outer = std::mem::take(&mut self.deepest);
        let operand = self.disjunction(depth)?;
        if self.current() == "implies" {
            self.deepest += 1;
            if self.deepest >= 40 {
                return fail(
                    "unsupported",
                    self.through(from),
                    "Steps formula nesting limit exceeded",
                );
            }
        }
        self.deepest = outer.max(self.deepest);
        Ok(operand)
    }

    fn end_relation(&self) -> Result<()> {
        if matches!(self.current(), "implies" | "iff") {
            return fail(
                "unsupported",
                self.here(),
                "Group one side in parentheses, as in `(A implies B) iff C` or `A implies (B iff C)`",
            );
        }
        Ok(())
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
        let first = self.index;
        let statement = self.formula(0)?;
        if self.current() != "}" {
            return fail("unsupported", self.here(), "Steps expects one formula");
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

    pub fn newline(&self) -> bool {
        self.source[self.tokens[self.index - 1].end..self.here().start].contains(['\n', '\r'])
    }

    // R-STEPS-30. Both abbreviations disappear here. Normalize the
    // written De Morgan form too, retaining the authored pivot grouping.
    fn reason(&mut self) -> Result<Formula<'a>> {
        if self.eat("lem") || self.eat("lnc") {
            self.expect("(")?;
            let pivot = self.formula(0)?;
            self.expect(")")?;
            return Ok(Formula::Or(vec![
                pivot.clone(),
                Formula::Not(Box::new(pivot)),
            ]));
        }
        let first = self.index;
        let mut reason = self.formula(0)?;
        // Only a complete, bare reason denotes the reflexivity rule.
        // Inside a term or formula, refl has its ordinary declared rank.
        if let Formula::Atomic(Atom::Predicate(t)) = &mut reason
            && t.name == "refl"
            && !self.tokens[first..self.index].windows(2).any(|pair| {
                &self.source[pair[0].clone()] == "refl" && &self.source[pair[1].clone()] == "("
            })
        {
            t.args = None;
        }
        if let Formula::Not(inner) = &reason
            && let Formula::And(parts) = inner.as_ref()
            && let [left, Formula::Not(right)] = parts.as_slice()
            && left == right.as_ref()
        {
            return Ok(Formula::Or(parts.clone()));
        }
        Ok(reason)
    }

    pub fn line(&mut self) -> Result<Line<'a>> {
        let line = match self.current() {
            "close" => {
                self.expect("close")?;
                Line::Close
            }
            "unrestrict"
                if crate::lex::lift_keyword(self.next(), self.heads.contains_key("unrestrict")) =>
            {
                self.expect("unrestrict")?;
                Line::Unrestrict(self.formula(0)?)
            }
            "unpack" => {
                self.expect("unpack")?;
                let formula = self.formula(0)?;
                if self.current() == "by" {
                    return fail(
                        "invalid",
                        self.here(),
                        "unpack takes no by clause. Establish the iff on an earlier line",
                    );
                }
                Line::Unpack(formula)
            }
            "assume" => {
                self.expect("assume")?;
                Line::Assume(self.formula(0)?)
            }
            "use" | "show" | "arith" | "match" | "if" | "induction" => {
                return fail(
                    "unsupported",
                    self.here(),
                    "Steps expects `assume F`, `F by rule(args)`, `F by G`, `t = t by refl` or `close`",
                );
            }
            _ => {
                let start = self.here().start;
                let written = self.formula(0)?;
                let span = self.through(start);
                if self.current() == "{" {
                    return fail(
                        "invalid",
                        span,
                        "A case belongs in `F by cases { .. }`, after the lines of its block",
                    );
                }
                self.expect("by")?;
                if self.at_block() {
                    return Ok(Line::ByCases(written, span));
                }
                let start = self.here().start;
                Line::By(written, self.reason()?, self.through(start))
            }
        };
        self.end_line()?;
        Ok(line)
    }

    /// Whether an `if` or `cases` block starts here. `cases` is otherwise
    /// an ordinary name.
    pub fn at_block(&self) -> bool {
        self.current() == "if" || (self.current() == "cases" && self.next() == "{")
    }

    /// Whether a case starts here, a heading and its brace.
    pub fn at_case(&mut self) -> bool {
        let here = (self.index, self.deepest);
        let found = self.current() == "else" || (self.formula(0).is_ok() && self.current() == "{");
        (self.index, self.deepest) = here;
        found
    }

    pub fn end_line(&self) -> Result<()> {
        if !matches!(self.current(), "" | "}") && !self.newline() {
            return fail("invalid", self.here(), "Expected the end of a proof line");
        }
        Ok(())
    }
}

#[cfg(test)]
mod iff_tests;
#[cfg(test)]
mod negation_tests;
