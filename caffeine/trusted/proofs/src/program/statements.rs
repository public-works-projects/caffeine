//! Functions, predicates and statements as they are declared.
use super::*;
use crate::guard::Guard;
use caffeine_language::read::{Missing, Text};
use caffeine_language::syntax::{Formula, Spec, Term};
use caffeine_language::types::{Type, Word};
use caffeine_propagator::{Cases, Core, Exhausted, PROOF, Shape};

// Work for one question about a declaration.
const QUESTION: usize = 262_144;

// A value after `match` with its type, and what one heading asks of it.
type Asked<'a> = ((Term<'a>, Type<'a>), Shape<'a>);

/// One question, paid from what the declarations have left.
pub(super) fn ask<T>(
    span: &Span,
    work: &mut usize,
    question: impl FnOnce(&mut usize) -> std::result::Result<T, Exhausted>,
) -> Result<T> {
    let before = QUESTION.min(*work);
    let mut own = before;
    let answer = question(&mut own);
    *work -= before - own;
    answer.or_else(|_| {
        let message = "Too much work for this line. Divide it, or the spec it stands in";
        fail("unsupported", span.clone(), message)
    })
}

impl<'a> Program<'a> {
    pub(super) fn signature(&mut self, p: &mut Reader<'a>, start: usize) -> Result<()> {
        let kind = p.current();
        p.expect(kind)?;
        let name = p.name()?;
        if kind == "sort" {
            self.declarations.push(("sort", name));
            return self.book.signature.sort(name, p.through(start));
        }
        let inputs = match p.current() {
            "(" => p.list(Reader::input)?,
            _ => vec![],
        };
        for (at, input) in inputs.iter().enumerate() {
            let mut before = inputs[..at].iter();
            if input.name != "_" && before.any(|old| old.name == input.name) {
                let message = format!("Two inputs have the name `{}`", input.name);
                return fail("invalid", input.span.clone(), message);
            }
        }
        let output = if kind == "function" {
            p.expect("->")?;
            Some(p.kind()?)
        } else {
            None
        };
        let span = p.through(start);
        let measure = match p.decreases() {
            true => Some(Measure::read(p, &inputs, &self.book.signature)?),
            false => None,
        };
        let kind = output.as_ref().map_or("pred", |_| "fun");
        self.declarations.push((kind, name));
        let sorts = inputs.iter().map(|input| input.sort.clone()).collect();
        self.book.signature.symbol(name, sorts, output, span)?;
        p.heads.insert(name, inputs.len());
        self.inputs.insert(name, (inputs, measure));
        Ok(())
    }

    pub(super) fn statement(&mut self, p: &mut Reader<'a>, start: usize) -> Result<()> {
        let postulate = p.eat("postulate");
        if postulate && p.newline() {
            return fail(
                "invalid",
                p.here(),
                "Write `postulate spec` or `postulate name` on one line",
            );
        }
        let inline = p.current() == "spec";
        let name = if inline {
            let (spec, text) = p.spec(start)?;
            self.book.signature.statement(&spec)?;
            let mut spec = self.written(spec, &text)?;
            self.guarded(&spec, "Say so beside it, as in", " implies ..")?;
            let name = spec.name;
            p.heads.insert(name, spec.params.len());
            spec.statement = spec.statement.long(&|_| false);
            self.book.specs.insert(name, spec);
            self.declarations.push(("spec", name));
            name
        } else {
            let name = p.name()?;
            self.pending(name, p.through(start), p)?;
            name
        };
        if postulate {
            self.declarations.push(("post", name));
            self.postulates
                .insert(name, if inline { "inline" } else { "separate" });
            self.book.standing.postulate(name);
        }
        Ok(())
    }

    /// The statement with the types of all its names: what only the types can
    /// tell about it, and whether each block
    /// has all its cases. Then a block says the same as "one of these holds,
    /// and there ..".
    pub(super) fn written(
        &mut self,
        spec: Spec<'a, Word<'a>>,
        text: &Text<'a>,
    ) -> Result<Spec<'a>> {
        let mut shapes = vec![];
        for one in &text.matched {
            let value = self.book.matched(&one.value, &spec.params, &one.span)?;
            let shape = self.book.shape(&one.pattern, &value.0, &value.1)?;
            shapes.push((value, shape));
        }
        // Each line first, to blame the right one. An empty branch is not in the
        // whole, so its condition is asked for alone.
        let signature = &self.book.signature;
        for (test, span) in &text.tests {
            signature.formula(test, &spec.params, span)?;
        }
        for line in &text.lines {
            signature.formula(&line.says, &spec.params, &line.span)?;
        }
        let statement = signature.formula(&spec.statement, &spec.params, &spec.statement_span)?;
        let mut work = self.left.unwrap_or(PROOF);
        for block in &text.missing {
            let left = self.left_out(block, &spec.params, &shapes, &mut work)?;
            if let Some(left) = left {
                let message = format!(
                    "These branches leave something out{left}. If you mean that, write an empty \
                     branch, as in `else {{ }}`"
                );
                return fail("invalid", block.span.clone(), message);
            }
        }
        self.left = Some(work);
        Ok(Spec {
            statement,
            name: spec.name,
            params: spec.params,
            span: spec.span,
            head_span: spec.head_span,
            statement_span: spec.statement_span,
            conclusion_span: spec.conclusion_span,
        })
    }

    // What no branch of a block covers, in words, if there is anything.
    fn left_out(
        &self,
        block: &Missing<'a>,
        params: &[Parameter<'a>],
        matched: &[Asked<'a>],
        work: &mut usize,
    ) -> Result<Option<String>> {
        let forms = &self.book.signature.forms;
        let typed = |one| self.book.signature.formula(one, params, &block.span);
        let known = block.known.iter().map(typed).collect::<Result<Vec<_>>>()?;
        let denied = block.denied.iter().map(typed).collect::<Result<Vec<_>>>()?;
        let open: Vec<_> = known.iter().chain(&denied).collect();
        let asked = (&block.span, &mut *work);
        if self.book.follows(&open, &Formula::False, asked)? {
            return Ok(None);
        }
        if block.values == 0 {
            return Ok(Some(String::new()));
        }
        // As for a `match` in a proof.
        let row = |&at: &usize| &matched[at..at + block.values];
        let rows = block.headings.iter().map(row);
        let cases = Cases {
            values: rows
                .clone()
                .take(1)
                .flatten()
                .map(|one| one.0.clone())
                .collect(),
            headings: rows
                .map(|row| row.iter().map(|one| one.1.clone()).collect())
                .collect(),
        };
        let known: Vec<_> = known.iter().collect();
        let left = ask(&block.span, work, |work| {
            Core::uncovered(forms, &known, &cases, work)
        })?;
        let left: Vec<_> = left.iter().map(|one| format!("`{one}`")).collect();
        Ok((!left.is_empty()).then(|| format!(": {}", left.join(", "))))
    }

    /// People read and trust a statement, so each part in it must be there.
    pub(super) fn guarded(&self, spec: &Spec<'a>, before: &str, after: &str) -> Result<()> {
        let signature = &self.book.signature;
        if signature.forms.is_empty() {
            return Ok(());
        }
        let guard = Guard { signature };
        let Some(need) = guard.needs(&spec.statement).into_iter().next() else {
            return Ok(());
        };
        let (value, part, tests) = (&need.value, need.part, need.tests());
        fail(
            "invalid",
            spec.statement_span.clone(),
            format!("`{part}({value})` is there only if `{tests}`. {before} `{tests}{after}`"),
        )
    }
}
