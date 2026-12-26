//! The headings of a `match`. A heading is an equation: `Cons(x, r)` for the
//! value `t` supposes `t = Cons(head(t), tail(t))`, and x is short for
//! `head(t)`. Local derivation: no new object appears in a branch, so a fact
//! about x means the same outside, with the long name.
use super::*;
use crate::replay::Book;
use caffeine_language::read::Pattern;
use caffeine_language::syntax::{Atom, Formula, Parameter, Term};
use caffeine_language::types::{Type, Word};
use caffeine_propagator::Shape;

pub type Short<'a> = Vec<(&'a str, Term<'a, Word<'a>>)>;

pub struct Heading<'a> {
    /// What it supposes, if it says anything.
    pub test: Option<Formula<'a>>,
    pub shapes: Vec<Shape<'a>>,
    pub names: Short<'a>,
    pub text: String,
}

impl<'a> Book<'a> {
    /// The values after `match`, each with its type.
    pub fn values(&self, p: &mut Reader<'a>, proof: &str) -> Result<Vec<(Term<'a>, Type<'a>)>> {
        let mut values = vec![];
        loop {
            let start = p.here().start;
            let value = p.value()?;
            let params = &self.specs[proof].params;
            values.push(self.matched(&value, params, &p.through(start))?);
            if !p.eat(",") {
                return Ok(values);
            }
        }
    }

    // A value after `match`, with its type.
    pub(super) fn matched(
        &self,
        value: &Term<'a, Word<'a>>,
        inputs: &[Parameter<'a>],
        span: &Span,
    ) -> Result<(Term<'a>, Type<'a>)> {
        let (value, kind) = self.signature.sort_of(value, inputs, span)?;
        let known = |kind: &&Type| self.signature.forms.is_kind(kind);
        let Some(kind) = kind.as_ref().filter(known) else {
            let mut message = format!("`{value}` has no forms, so it cannot be matched");
            if self.signature.numbers && kind.is_some_and(|kind| kind.is_whole()) {
                message += ". For a number write `if`";
            }
            return fail("invalid", span.clone(), message);
        };
        Ok((value, kind.clone()))
    }

    pub fn heading(
        &self,
        p: &mut Reader<'a>,
        proof: &str,
        values: &[(Term<'a>, Type<'a>)],
    ) -> Result<Heading<'a>> {
        let start = p.here().start;
        let mut patterns = vec![p.pattern(0)?];
        while p.eat(",") {
            patterns.push(p.pattern(0)?);
        }
        let span = p.through(start);
        if patterns.len() != values.len() {
            return fail(
                "invalid",
                span,
                format!(
                    "Expected a form for each of the {} matched values, found {}",
                    values.len(),
                    patterns.len()
                ),
            );
        }
        let outer = p.short.len();
        let (mut shapes, mut tests) = (vec![], vec![]);
        for (pattern, (value, kind)) in patterns.iter().zip(values) {
            let shape = self.shape(pattern, value, kind)?;
            let term = p.meaning(pattern, value, &self.specs[proof].params)?;
            if matches!(shape, Shape::Form(..)) {
                tests.push(Formula::Atomic(Atom::Equal(value.clone(), term)));
            }
            shapes.push(shape);
        }
        let names = p.short.split_off(outer);
        let text: Vec<_> = patterns.iter().map(ToString::to_string).collect();
        Ok(Heading {
            test: match tests.len() {
                0 | 1 => tests.pop(),
                _ => Some(Formula::And(tests)),
            },
            shapes,
            names,
            text: text.join(", "),
        })
    }

    // Whether these forms and names can stand for a value of this type.
    pub(super) fn shape(
        &self,
        pattern: &Pattern<'a>,
        value: &Term<'a>,
        kind: &Type<'a>,
    ) -> Result<Shape<'a>> {
        let name = pattern.name;
        let wrong = |message: String| fail("invalid", pattern.span.clone(), message);
        let args = pattern.args.as_deref();
        if let Some(form) = self.signature.forms.named(name) {
            if form.kind != *kind {
                return wrong(format!(
                    "`{name}` is not a form of {kind}, the type of `{value}`"
                ));
            }
            let args = args.unwrap_or_default();
            if args.len() != form.parts.len() {
                return wrong(format!(
                    "`{name}` has {} parts, found {}. Write `_` for one you do not need",
                    form.parts.len(),
                    args.len()
                ));
            }
            let parts = args.iter().zip(&form.parts);
            let shapes = parts.map(|(arg, (part, sort))| self.shape(arg, &value.part(part), sort));
            return Ok(Shape::Form(
                form.name.clone(),
                shapes.collect::<Result<_>>()?,
            ));
        }
        if args.is_some() {
            return wrong(format!("`{name}` is not a form of {kind}"));
        }
        if name != "_" && self.signature.taken(name) {
            return wrong(format!("`{name}` is already declared. Choose a new name"));
        }
        Ok(Shape::Any)
    }
}
