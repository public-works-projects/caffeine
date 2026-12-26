//! `def f(..)` with its lines. A line says what `f` is where its headings and
//! its condition hold. The names in a heading are short for parts of the
//! inputs, as in a `match`, so a line is an implication about the inputs.
mod agree;
mod lines;
mod smaller;

use super::*;
use crate::guard::Guard;
use crate::measure::{Measure, Relation, circle, hint, unshown};
use crate::replay::Definition;
use caffeine_language::syntax::{Atom, Formula, Parameter, Term};
use caffeine_propagator::{Core, Shape, Sizes};
use std::collections::BTreeSet;

// Work for one question about a definition.
const QUESTION: usize = 262_144;

/// The first line of a definition, up to its brace.
pub(super) struct Head<'a> {
    name: &'a str,
    params: Vec<Parameter<'a>>,
    output: Option<&'a str>,
    span: Span,
    // Where its measure and its lines are read from.
    place: usize,
}

// What a line says that `f` is.
enum Answer<'a> {
    Value(Term<'a>),
    Holds(bool),
    Same(Formula<'a>),
}

struct Entry<'a> {
    span: Span,
    otherwise: bool,
    shapes: Vec<Shape<'a>>,
    // The headings and the condition, without what `else` adds.
    own: Vec<Formula<'a>>,
    guard: Vec<Formula<'a>>,
    answer: Answer<'a>,
}

struct Body<'a> {
    head: Head<'a>,
    measure: Option<Measure>,
    entries: Vec<Entry<'a>>,
}

// One place where a definition uses one from its own group, or itself.
struct Call<'a> {
    from: usize,
    entry: usize,
    to: usize,
    call: Term<'a>,
    // What its own line supposes there, besides the headings.
    known: Vec<Formula<'a>>,
}

fn all<'a>(mut parts: Vec<Formula<'a>>) -> Option<Formula<'a>> {
    match parts.len() {
        0 | 1 => parts.pop(),
        _ => Some(Formula::And(parts)),
    }
}

impl<'a> Entry<'a> {
    fn formula(&self, call: &Term<'a>) -> Formula<'a> {
        let says = self.answer.says(call.clone());
        match all(self.guard.clone()) {
            Some(guard) => Formula::Implies(Box::new(guard), Box::new(says)),
            None => says,
        }
    }
}

impl<'a> Body<'a> {
    fn call(&self) -> Term<'a> {
        let inputs = self.head.params.iter().map(Parameter::local);
        Term::call(self.head.name, inputs.collect())
    }

    // The inputs that some line asks for their form.
    fn asked(&self) -> Vec<usize> {
        let tested = |at: &usize| {
            let mut shapes = self.entries.iter().map(|entry| &entry.shapes[*at]);
            shapes.any(|shape| matches!(shape, Shape::Form(..)))
        };
        (0..self.head.params.len()).filter(tested).collect()
    }
}

impl<'a> Program<'a> {
    pub(super) fn definition_head(&mut self, p: &mut Reader<'a>) -> Result<Head<'a>> {
        let start = p.here().start;
        p.expect("def")?;
        let name = p.name()?;
        let params = match p.current() {
            "(" => p.list(Reader::parameter)?,
            _ => vec![],
        };
        let output = match p.eat("->") {
            true => Some(p.name()?),
            false => None,
        };
        let span = p.through(start);
        let inputs: Vec<_> = params.iter().map(|param| param.sort).collect();
        p.heads.insert(name, inputs.len());
        let kind = output.map_or("pred", |_| "fun");
        self.declarations.push((kind, name));
        let signature = &mut self.book.signature;
        signature.symbol(name, inputs, output, span.clone())?;
        Ok(Head {
            name,
            params,
            output,
            span,
            place: p.place(),
        })
    }

    /// Read every definition, then ask whether each can be meant.
    pub(super) fn definitions(&mut self, p: &mut Reader<'a>, heads: Vec<Head<'a>>) -> Result<()> {
        let mut bodies = vec![];
        for head in heads {
            p.go(head.place);
            bodies.push(self.book.body(p, head)?);
        }
        let mut work = self.left.unwrap_or(caffeine_propagator::PROOF);
        for body in &bodies {
            self.book.agree(p, body, &mut work)?;
        }
        self.book.shrink(p, &bodies, &mut work)?;
        self.left = Some(work);
        for body in bodies {
            let call = body.call();
            let rules = body.entries.iter().map(|entry| entry.formula(&call));
            let rules = rules.map(|rule| rule.long(&|_| false)).collect();
            let head = body.head;
            let definition = Definition {
                params: head.params,
                span: head.span,
                says: all(rules).expect("a line"),
            };
            self.book.definitions.insert(head.name, definition);
        }
        Ok(())
    }
}

impl<'a> Book<'a> {
    fn body(&self, p: &mut Reader<'a>, head: Head<'a>) -> Result<Body<'a>> {
        let mut seen = BTreeSet::new();
        for param in &head.params {
            let name = param.name;
            if name == "_" {
                return fail("invalid", param.span.clone(), "Give this input a name");
            }
            if self.signature.taken(name) || !seen.insert(name) {
                return fail(
                    "invalid",
                    param.span.clone(),
                    format!("Input `{name}` is already in use. Rename the input."),
                );
            }
        }
        let measure = match p.decreases() {
            true => {
                let forms = &self.signature.forms;
                Some(Measure::read(p, &head.params, &|sort| forms.is_kind(sort))?)
            }
            false => None,
        };
        p.expect("{")?;
        let mut body = Body {
            head,
            measure,
            entries: vec![],
        };
        while !p.eat("}") {
            if p.current().is_empty() {
                return fail("invalid", p.here(), "Expected `}`");
            }
            let entry = self.entry(p, &body)?;
            let formula = entry.formula(&body.call());
            let guard = Guard {
                signature: &self.signature,
                locals: &body.head.params,
            };
            if let Some(need) = guard.needs(&formula).first() {
                let (part, value, tests) = (need.part, &need.value, need.tests());
                return fail(
                    "invalid",
                    entry.span,
                    format!(
                        "`{part}({value})` is there only if `{tests}`. Name it in the heading, \
                         or say so in the condition"
                    ),
                );
            }
            body.entries.push(entry);
        }
        if body.entries.is_empty() {
            let name = body.head.name;
            return fail(
                "invalid",
                body.head.span,
                format!(
                    "Say what `{name}` is. For one that stays open write `function` or `predicate`"
                ),
            );
        }
        Ok(body)
    }
}

fn ask<T>(
    span: Span,
    work: &mut usize,
    question: impl FnOnce(&mut usize) -> std::result::Result<T, caffeine_propagator::Exhausted>,
) -> Result<T> {
    let before = QUESTION.min(*work);
    let mut own = before;
    let answer = question(&mut own);
    *work -= before - own;
    match answer {
        Ok(answer) => Ok(answer),
        Err(_) => fail(
            "unsupported",
            span,
            "Too much work for this line. Divide the definition",
        ),
    }
}
