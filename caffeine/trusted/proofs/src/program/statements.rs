//! Functions, predicates and statements as they are declared.
use super::*;
use crate::guard::Guard;
use caffeine_language::read::Text;
use caffeine_language::syntax::{Formula, Spec};
use caffeine_propagator::{Core, Exhausted, PROOF};

// Work for one question about a declaration.
const QUESTION: usize = 262_144;

pub(super) const NO_STEPS: &str = "The proofs named after `by` show that the steps of a function \
     fit together. No `def spec` gives it a step";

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
            Some(p.name()?)
        } else {
            None
        };
        let span = p.through(start);
        let measure = match p.decreases() {
            true => {
                let forms = &self.book.signature.forms;
                Some(Measure::read(p, &inputs, &|sort| forms.is_kind(sort))?)
            }
            false => None,
        };
        let place = p.place();
        if let Some((_, first)) = p.named_proofs()?.into_iter().next() {
            if !self.book.defines() {
                return fail("invalid", first, NO_STEPS);
            }
            self.glue.insert(name, place);
        }
        let kind = output.map_or("pred", |_| "fun");
        self.declarations.push((kind, name));
        let sorts = inputs.iter().map(|input| input.sort).collect();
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
            let (mut spec, text) = p.spec(start)?;
            self.book.signature.statement(&spec)?;
            self.written(&spec, &text)?;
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

    /// What only the types can tell about a statement, and whether each block
    /// has all its cases. Then a block says the same as "one of these holds,
    /// and there ..".
    pub(super) fn written(&mut self, spec: &Spec<'a>, text: &Text<'a>) -> Result<()> {
        for one in &text.matched {
            let kind = self.book.matched(&one.value, &spec.params, &one.span)?;
            self.book.shape(&one.pattern, &one.value, kind)?;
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
        signature.formula(&spec.statement, &spec.params, &spec.statement_span)?;
        let mut work = self.left.unwrap_or(PROOF);
        for (open, span) in &text.missing {
            let open: Vec<_> = open.iter().collect();
            let forms = &self.book.signature.forms;
            let whole = ask(span, &mut work, |work| {
                Core::follows(forms, &open, &Formula::False, work)
            })?;
            if !whole {
                return fail(
                    "invalid",
                    span.clone(),
                    "These branches leave something out. If you mean that, write an empty branch, \
                     as in `else { }`",
                );
            }
        }
        self.left = Some(work);
        Ok(())
    }

    /// People read and trust a statement, so each part in it must be there.
    pub(super) fn guarded(&self, spec: &Spec<'a>, before: &str, after: &str) -> Result<()> {
        let signature = &self.book.signature;
        if signature.forms.is_empty() {
            return Ok(());
        }
        let guard = Guard {
            signature,
            locals: &spec.params,
        };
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
