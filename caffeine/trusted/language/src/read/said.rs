//! What a statement says: lines, and `if` and `match` around them. A block is
//! short for implications, one for each branch. In a proof the same words
//! begin a block with reasons, so only a statement reads them here.
use super::*;

/// A line, and what is supposed around it.
pub struct Under<'a, N = Word<'a>> {
    pub known: Vec<Formula<'a, N>>,
    pub says: Formula<'a, N>,
    pub span: Span,
}

/// A value after `match`, and one form that a heading compares it with.
pub struct Matched<'a> {
    pub value: Term<'a, Word<'a>>,
    pub span: Span,
    pub pattern: Pattern<'a>,
}

/// A block without a last `else`. What none of its branches covers must be
/// impossible.
pub struct Missing<'a> {
    /// What is supposed around the block.
    pub known: Vec<Formula<'a, Word<'a>>>,
    /// The denial of each branch.
    pub denied: Vec<Formula<'a, Word<'a>>>,
    /// Where each heading of a `match` begins in `matched`, with one entry for
    /// each value.
    pub headings: Vec<usize>,
    pub values: usize,
    pub span: Span,
}

/// What the reader knows inside a statement, and what it leaves to ask.
#[derive(Default)]
pub struct Text<'a> {
    /// All that it says, line by line.
    pub lines: Vec<Under<'a>>,
    /// How many empty branches it has: the cases left open.
    pub open: usize,
    /// The conditions after `if`.
    pub tests: Vec<(Formula<'a, Word<'a>>, Span)>,
    pub matched: Vec<Matched<'a>>,
    pub missing: Vec<Missing<'a>>,
    pub(super) inputs: Vec<Parameter<'a>>,
    // What is supposed where the reader stands.
    pub(super) known: Vec<Formula<'a, Word<'a>>>,
}

const ALONE: &str = "Expected the end of a line. A block that is part of a longer formula \
    stands in parentheses";

// What a branch supposes besides the denials that `else` brings. Without a
// test it is all the rest.
struct Heading<'a> {
    otherwise: bool,
    test: Option<Formula<'a, Word<'a>>>,
}

/// All of these, if there are any.
pub fn all<'a, N>(mut parts: Vec<Formula<'a, N>>) -> Option<Formula<'a, N>> {
    match parts.len() {
        0 | 1 => parts.pop(),
        _ => Some(Formula::And(parts)),
    }
}

// What a block says in which every branch is empty.
fn nothing(says: &Formula<Word>) -> bool {
    match says {
        Formula::Not(inner) => matches!(**inner, Formula::False),
        Formula::And(parts) => parts.iter().all(nothing),
        Formula::Implies(_, tail) => nothing(tail),
        _ => false,
    }
}

impl<'a> Text<'a> {
    fn mark(&self) -> (usize, usize) {
        (self.lines.len(), self.open)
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
    pub(super) fn grouped(&mut self, depth: usize) -> Result<Formula<'a, Word<'a>>> {
        if self.statement.is_none() {
            let word = self.current();
            let message = format!(
                "In a proof `{word}` is a block that stands alone, with a reason on each line \
                 inside. Here write its branches out with `implies`"
            );
            return fail("invalid", self.here(), message);
        }
        let says = self.branches(depth)?;
        if matches!(self.current(), "and" | "or" | "implies" | "iff") {
            return fail("unsupported", self.here(), ALONE);
        }
        Ok(says.unwrap_or_else(|| Formula::Not(Box::new(Formula::False))))
    }

    /// The lines up to the closing brace, as one formula. None if there is
    /// no line, or none in any branch.
    pub(super) fn lines(&mut self, depth: usize) -> Result<Option<Formula<'a, Word<'a>>>> {
        self.expect("{")?;
        let (mut lines, mut first) = (vec![], true);
        while !self.eat("}") {
            if self.current().is_empty() || self.begins(self.index) {
                self.expect("}")?;
            }
            if !first && !self.newline() {
                return fail("unsupported", self.here(), ALONE);
            }
            first = false;
            lines.extend(self.said(depth)?);
        }
        if first {
            let text = self.text_mut();
            text.open += 1;
        }
        Ok(all(lines))
    }

    fn said(&mut self, depth: usize) -> Result<Option<Formula<'a, Word<'a>>>> {
        if self.at_branches() {
            return self.branches(depth);
        }
        let start = self.here().start;
        let (before, open) = self.mark();
        let says = self.formula(depth)?;
        let span = self.through(start);
        let text = self.text_mut();
        if text.open > open && nothing(&says) {
            return Ok(None);
        }
        // The lines of a block in it have their own places. They are all of
        // it, or it stands here as one line.
        let own = text.lines[before..].iter();
        if own.map(|line| line.says.claims()).sum::<usize>() != says.claims() {
            text.lines.truncate(before);
            text.lines.push(Under {
                known: text.known.clone(),
                says: says.clone(),
                span,
            });
        }
        Ok(Some(says))
    }

    fn text_mut(&mut self) -> &mut Text<'a> {
        self.statement.as_mut().expect("a statement")
    }

    /// Suppose this for what is read next. Only a statement asks for it.
    pub(super) fn suppose(&mut self, formulas: &[Formula<'a, Word<'a>>]) {
        if let Some(text) = &mut self.statement {
            text.known.extend_from_slice(formulas);
        }
    }

    pub(super) fn forget(&mut self, count: usize) {
        if let Some(text) = &mut self.statement {
            text.known.truncate(text.known.len() - count);
        }
    }

    /// Where the lines of the next part begin.
    pub(super) fn mark(&self) -> (usize, usize) {
        self.statement.as_ref().map_or((0, 0), Text::mark)
    }

    /// The part read since then is not said, only a part of what is said. So
    /// its lines say nothing, and its empty branches leave nothing open.
    pub(super) fn not_said(&mut self, mark: (usize, usize)) {
        if let Some(text) = &mut self.statement {
            text.lines.truncate(mark.0);
            text.open = mark.1;
        }
    }

    /// `if A { F } else { G }` says `A implies F` and `not A implies G`.
    /// `match v { C(x) { F } else { G } }` says the same with `v = C(x)` for
    /// A, where x is short for the part of v.
    fn branches(&mut self, depth: usize) -> Result<Option<Formula<'a, Word<'a>>>> {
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
        let (mut failed, mut branches, mut headings) = (vec![], vec![], vec![]);
        loop {
            let outer = self.short.len();
            let start = self.here().start;
            headings.push(self.text_mut().matched.len());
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
            if form == "if"
                && let Some(test) = supposes.last().filter(|_| !rest)
            {
                let (test, span) = (test.clone(), self.through(start));
                self.text_mut().tests.push((test, span));
            }
            self.suppose(&supposes);
            let lines = match form == "if" && rest && self.current() == "if" {
                true => {
                    let chain = self.open_branch()?;
                    let block = self.branches(depth)?;
                    self.close_branch(chain)?;
                    block
                }
                false => self.lines(depth + 1)?,
            };
            self.forget(supposes.len());
            self.short.truncate(outer);
            branches.extend(lines.map(|lines| match all(supposes) {
                Some(test) => Formula::Implies(Box::new(test), Box::new(lines)),
                None => lines,
            }));
            if rest {
                break;
            }
            let more = match form {
                "if" => self.current() == "else",
                _ => self.current() != "}",
            };
            if !more {
                let text = self.text_mut();
                text.missing.push(Missing {
                    known: text.known.clone(),
                    denied: failed,
                    headings,
                    values: values.len(),
                    span: word,
                });
                break;
            }
        }
        if form == "match" {
            self.expect("}")?;
        }
        Ok(all(branches))
    }

    fn heading(
        &mut self,
        form: &str,
        values: &[(Term<'a, Word<'a>>, Span)],
        first: bool,
        depth: usize,
    ) -> Result<Heading<'a>> {
        let start = self.here().start;
        let otherwise = self.eat("else");
        if otherwise && first {
            let message = "Write a branch before `else`";
            return fail("invalid", self.through(start), message);
        }
        if otherwise && (self.current() == "{" || form == "if" && self.current() == "if") {
            let test = None;
            return Ok(Heading { otherwise, test });
        }
        if form == "if" {
            let mark = self.mark();
            let test = Some(self.formula(depth)?);
            self.not_said(mark);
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
            let text = self.text_mut();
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
    pub fn meaning<N: Name<'a>>(
        &mut self,
        pattern: &Pattern<'a>,
        value: &Term<'a, N>,
        inputs: &[Parameter<'a>],
    ) -> Result<Term<'a, N>> {
        let name = pattern.name;
        if let Some(form) = self.forms.named(name) {
            let (kind, parts) = (form.name.clone(), form.parts.iter());
            let parts: Vec<_> = parts.map(|part| value.part(&part.0)).collect();
            let args = pattern.args.iter().flatten().zip(&parts);
            let args = args.map(|(arg, part)| self.meaning(arg, part, inputs));
            return Ok(Term::call(kind.into(), args.collect::<Result<_>>()?));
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
        self.short.push((name, meaning.bare()));
        Ok(meaning)
    }
}
