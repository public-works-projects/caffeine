//! The headings of a `match`. A heading is an equation: `Cons(x, r)` for the
//! value `t` supposes `t = Cons(head(t), tail(t))`, and x is short for
//! `head(t)`. Local derivation: no new object appears in a branch, so a fact
//! about x means the same outside, with the long name.
use super::*;
use crate::core::Shape;
use crate::read::Pattern;
use crate::replay::Book;
use crate::syntax::{Atom, Formula, Parameter, Term};

pub(super) type Short<'a> = Vec<(&'a str, Term<'a>)>;

pub(super) struct Heading<'a> {
    /// What it supposes, if it says anything.
    pub test: Option<Formula<'a>>,
    pub shapes: Vec<Shape<'a>>,
    pub names: Short<'a>,
    pub text: String,
}

impl<'a> Book<'a> {
    /// The values after `match`, each with its type.
    pub(super) fn values(
        &self,
        p: &mut Reader<'a>,
        proof: &str,
    ) -> Result<Vec<(Term<'a>, &'a str)>> {
        let mut values = vec![];
        loop {
            let start = p.here().start;
            let value = p.value()?;
            let span = p.through(start);
            let params = &self.specs[proof].params;
            let kind = self.signature.sort_of(&value, params, &span)?;
            let Some(kind) = kind.filter(|kind| self.signature.forms.is_kind(kind)) else {
                return fail(
                    "invalid",
                    span,
                    format!("`{value}` has no forms, so it cannot be matched"),
                );
            };
            values.push((value, kind));
            if !p.eat(",") {
                return Ok(values);
            }
        }
    }

    pub(super) fn heading(
        &self,
        p: &mut Reader<'a>,
        proof: &str,
        values: &[(Term<'a>, &'a str)],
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
        let mut names = vec![];
        let mut shapes = vec![];
        let mut tests = vec![];
        for (pattern, (value, kind)) in patterns.iter().zip(values) {
            let sight = (&*p, self.specs[proof].params.as_slice());
            let (term, shape) = self.pattern(pattern, value, kind, sight, &mut names)?;
            if matches!(shape, Shape::Form(..)) {
                tests.push(Formula::Atomic(Atom::Equal(value.clone(), term)));
            }
            shapes.push(shape);
        }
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

    // What the pattern says that this value is, and the names it gives.
    pub(super) fn pattern(
        &self,
        pattern: &Pattern<'a>,
        value: &Term<'a>,
        kind: &str,
        (p, inputs): (&Reader<'a>, &[Parameter<'a>]),
        names: &mut Short<'a>,
    ) -> Result<(Term<'a>, Shape<'a>)> {
        let name = pattern.name;
        let wrong = |message: String| fail("invalid", pattern.span.clone(), message);
        let args = pattern.args.as_deref();
        if let Some(form) = self.signature.forms.named(name) {
            if form.kind != kind {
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
            let (mut terms, mut shapes) = (vec![], vec![]);
            for (arg, (part, sort)) in args.iter().zip(&form.parts) {
                let part = value.part(part);
                let (term, shape) = self.pattern(arg, &part, sort, (p, inputs), names)?;
                terms.push(term);
                shapes.push(shape);
            }
            return Ok((Term::call(form.name, terms), Shape::Form(form.name, shapes)));
        }
        if args.is_some() {
            return wrong(format!("`{name}` is not a form of {kind}"));
        }
        if name == "_" {
            return Ok((value.clone(), Shape::Any));
        }
        let mut sight = names.iter().chain(&p.short);
        if inputs.iter().any(|input| input.name == name) || sight.any(|known| known.0 == name) {
            return wrong(format!(
                "`{name}` already stands for a value here. Choose a new name"
            ));
        }
        if self.signature.taken(name) {
            return wrong(format!("`{name}` is already declared. Choose a new name"));
        }
        let mut meaning = value.clone();
        meaning.short = Some(name);
        names.push((name, meaning.clone()));
        Ok((meaning, Shape::Any))
    }
}
