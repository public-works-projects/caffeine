//! What a statement says: lines, and `if` and `match` around them. A block is
//! short for implications, one for each branch. In a proof the same words
//! begin a block with reasons, so only a statement reads them here.
use super::*;

pub enum Said<'a> {
    Line(Formula<'a>, Span),
    Branches(Vec<Branch<'a>>),
}

/// Lines under conditions. Without a line it leaves its case open.
pub struct Branch<'a> {
    pub supposes: Vec<Formula<'a>>,
    pub heading: Span,
    pub lines: Vec<Said<'a>>,
}

/// A value after `match`, and one form that a heading compares it with.
pub struct Matched<'a> {
    pub value: Term<'a>,
    pub span: Span,
    pub pattern: Pattern<'a>,
}

/// What the reader knows inside a statement, and what it leaves to ask.
#[derive(Default)]
pub struct Text<'a> {
    pub lines: Vec<Said<'a>>,
    pub matched: Vec<Matched<'a>>,
    /// Blocks without a last `else`: what holds if no branch does, and where.
    /// Such a case must be impossible.
    pub missing: Vec<(Vec<Formula<'a>>, Span)>,
    pub(super) inputs: Vec<Parameter<'a>>,
    // What is supposed where the reader stands.
    pub(super) known: Vec<Formula<'a>>,
}

// What a branch supposes besides the denials that `else` brings. Without a
// test it is all the rest.
struct Heading<'a> {
    otherwise: bool,
    test: Option<Formula<'a>>,
}

/// All of these, if there are any.
pub fn all(mut parts: Vec<Formula>) -> Option<Formula> {
    match parts.len() {
        0 | 1 => parts.pop(),
        _ => Some(Formula::And(parts)),
    }
}

/// The same as one formula. None if every branch is empty.
pub fn says<'a>(lines: &[Said<'a>]) -> Option<Formula<'a>> {
    let line = |line: &Said<'a>| match line {
        Said::Line(formula, _) => Some(formula.clone()),
        Said::Branches(branches) => all(branches.iter().filter_map(Branch::says).collect()),
    };
    all(lines.iter().filter_map(line).collect())
}

impl<'a> Branch<'a> {
    fn says(&self) -> Option<Formula<'a>> {
        let lines = says(&self.lines)?;
        Some(match all(self.supposes.clone()) {
            Some(test) => Formula::Implies(Box::new(test), Box::new(lines)),
            None => lines,
        })
    }
}

impl<'a> Reader<'a> {
    /// Whether `if` or `match` begins a block here. `match` is an ordinary
    /// name where no data type is declared.
    pub(super) fn at_branches(&self) -> bool {
        match self.current() {
            "if" => true,
            "match" => !self.forms.is_empty() && !self.heads.contains_key("match"),
            _ => false,
        }
    }

    /// A block as a part of a formula.
    pub(super) fn grouped(&mut self, depth: usize) -> Result<Formula<'a>> {
        if self.statement.is_none() {
            let word = self.current();
            let message = format!(
                "In a proof `{word}` is a block that stands alone, with a reason on each line \
                 inside. Here write its branches out with `implies`"
            );
            return fail("invalid", self.here(), message);
        }
        let block = Said::Branches(self.branches(depth)?);
        let nothing = || Formula::Not(Box::new(Formula::False));
        Ok(says(&[block]).unwrap_or_else(nothing))
    }

    /// The lines up to the closing brace. Together they say all of it.
    pub(super) fn lines(&mut self, depth: usize) -> Result<Vec<Said<'a>>> {
        self.expect("{")?;
        let mut lines = vec![];
        while !self.eat("}") {
            if !lines.is_empty() && !self.newline() {
                let message = "Expected the end of a line. A block that is part of a longer \
                    formula stands in parentheses";
                return fail("unsupported", self.here(), message);
            }
            lines.push(self.said(depth)?);
        }
        Ok(lines)
    }

    fn said(&mut self, depth: usize) -> Result<Said<'a>> {
        if self.at_branches() {
            return Ok(Said::Branches(self.branches(depth)?));
        }
        let (at, start) = (self.index, self.here().start);
        let text = self.statement.as_ref().expect("a statement");
        let before = (text.matched.len(), text.missing.len(), self.written_out);
        // `A implies match ..` is a block with one branch.
        let mut supposes = vec![self.disjunction(depth)?];
        while self.eat("implies") && !self.at_branches() && supposes.len() < 40 {
            supposes.push(self.disjunction(depth)?);
        }
        if !self.at_branches() {
            self.index = at;
            let text = self.statement.as_mut().expect("a statement");
            text.matched.truncate(before.0);
            text.missing.truncate(before.1);
            self.written_out = before.2;
            let formula = self.formula(depth)?;
            return Ok(Said::Line(formula, self.through(start)));
        }
        let heading = self.through(start);
        self.suppose(&supposes);
        let lines = vec![Said::Branches(self.branches(depth + 1)?)];
        self.forget(supposes.len());
        Ok(Said::Branches(vec![Branch {
            supposes,
            heading,
            lines,
        }]))
    }

    fn suppose(&mut self, formulas: &[Formula<'a>]) {
        let text = self.statement.as_mut().expect("a statement");
        text.known.extend_from_slice(formulas);
    }

    fn forget(&mut self, count: usize) {
        let text = self.statement.as_mut().expect("a statement");
        text.known.truncate(text.known.len() - count);
    }

    /// `if A { F } else { G }` says `A implies F` and `not A implies G`.
    /// `match v { C(x) { F } else { G } }` says the same with `v = C(x)` for
    /// A, where x is short for the part of v.
    fn branches(&mut self, depth: usize) -> Result<Vec<Branch<'a>>> {
        if depth >= 40 {
            return fail("unsupported", self.here(), "Formula nesting limit exceeded");
        }
        let (form, word) = (self.current(), self.here());
        self.expect(form)?;
        let mut values = vec![];
        if form == "match" {
            loop {
                let start = self.here().start;
                values.push((self.value()?, self.through(start)));
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("{")?;
        }
        let (mut failed, mut branches) = (vec![], vec![]);
        loop {
            let outer = self.short.len();
            let start = self.here().start;
            let found = self.heading(form, &values, failed.is_empty(), depth + 1)?;
            let mut supposes = match found.otherwise {
                true => failed.clone(),
                false => vec![],
            };
            let rest = found.test.is_none();
            if let Some(test) = found.test {
                failed.push(Formula::Not(Box::new(test.clone())));
                supposes.push(test);
            }
            let heading = self.through(start);
            self.suppose(&supposes);
            let lines = self.lines(depth + 1)?;
            self.forget(supposes.len());
            self.short.truncate(outer);
            branches.push(Branch {
                supposes,
                heading,
                lines,
            });
            if rest {
                break;
            }
            let more = match form {
                "if" => self.current() == "else",
                _ => self.current() != "}",
            };
            if !more {
                let text = self.statement.as_mut().expect("a statement");
                let open = text.known.iter().cloned().chain(failed).collect();
                text.missing.push((open, word));
                break;
            }
        }
        if form == "match" {
            self.expect("}")?;
        }
        Ok(branches)
    }

    fn heading(
        &mut self,
        form: &str,
        values: &[(Term<'a>, Span)],
        first: bool,
        depth: usize,
    ) -> Result<Heading<'a>> {
        let start = self.here().start;
        let otherwise = self.eat("else");
        if otherwise && first {
            let message = "Write a branch before `else`";
            return fail("invalid", self.through(start), message);
        }
        if otherwise && form == "if" && self.current() == "if" {
            return fail("invalid", self.here(), "Write `else { if .. { .. } }`");
        }
        if otherwise && self.current() == "{" {
            let test = None;
            return Ok(Heading { otherwise, test });
        }
        if form == "if" {
            let test = Some(self.formula(depth)?);
            return Ok(Heading { otherwise, test });
        }
        let inputs = self.statement.as_ref().expect("a statement").inputs.clone();
        let mut tests = vec![];
        for (at, (value, span)) in values.iter().enumerate() {
            if at > 0 {
                self.expect(",")?;
            }
            let pattern = self.pattern(0)?;
            let term = self.meaning(&pattern, value, &inputs)?;
            if self.forms.named(pattern.name).is_some() {
                tests.push(Formula::Atomic(Atom::Equal(value.clone(), term)));
            }
            let text = self.statement.as_mut().expect("a statement");
            text.matched.push(Matched {
                value: value.clone(),
                span: span.clone(),
                pattern,
            });
        }
        let test = all(tests);
        if test.is_none() {
            return fail(
                "invalid",
                self.through(start),
                "This heading names no form, so it says nothing. Write `else { .. }` as the last \
                 branch",
            );
        }
        Ok(Heading { otherwise, test })
    }

    /// What a heading says that this value is. Its names are short for parts
    /// of the value. Whether the forms fit the types is asked elsewhere.
    pub fn meaning(
        &mut self,
        pattern: &Pattern<'a>,
        value: &Term<'a>,
        inputs: &[Parameter<'a>],
    ) -> Result<Term<'a>> {
        let name = pattern.name;
        if let Some(form) = self.forms.named(name) {
            let (kind, parts) = (form.name, form.parts.iter());
            let parts: Vec<_> = parts.map(|part| value.part(part.0)).collect();
            let args = pattern.args.iter().flatten().zip(&parts);
            let args = args.map(|(arg, part)| self.meaning(arg, part, inputs));
            return Ok(Term::call(kind, args.collect::<Result<_>>()?));
        }
        let mut meaning = value.clone();
        if name == "_" {
            // Like a name, it stands where its form is supposed.
            meaning.short = self.statement.is_some().then_some(name);
            return Ok(meaning);
        }
        if inputs.iter().any(|input| input.name == name)
            || self.short.iter().any(|known| known.0 == name)
        {
            let message = format!("`{name}` already stands for a value here. Choose a new name");
            return fail("invalid", pattern.span.clone(), message);
        }
        meaning.short = Some(name);
        self.short.push((name, meaning.clone()));
        Ok(meaning)
    }
}
