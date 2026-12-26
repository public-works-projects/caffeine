//! R-STEPS-01. Sorted terms and capture-free simultaneous specialization.
//! [PopescuRosu2015] Popescu and Roșu, Term-Generic Logic, §2.3, Lemma 2.7(1–2).
//! The fragment has only header binders. An actual belongs to the caller's
//! context, so substitution never descends into an inserted term.
use crate::forms::Forms;
use crate::syntax::{Atom, Formula, Parameter, Spec, Term};
use crate::types::Type;
use crate::{Result, Span, fail};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Clone)]
pub struct Rank<'a> {
    pub inputs: Vec<Type<'a>>,
    pub output: Option<Type<'a>>,
}

#[derive(Clone, Default)]
pub struct Signature<'a> {
    names: BTreeSet<&'a str>,
    parameters: BTreeSet<&'a str>,
    statements: BTreeSet<&'a str>,
    pub sorts: BTreeSet<&'a str>,
    pub symbols: BTreeMap<&'a str, Rank<'a>>,
    pub forms: Rc<Forms<'a>>,
    /// Whether whole numbers stand in the file.
    pub numbers: bool,
}

impl<'a> Signature<'a> {
    fn fresh(&mut self, name: &'a str, span: &Span) -> Result<()> {
        if self.names.insert(name) {
            return Ok(());
        }
        fail(
            "invalid",
            span.clone(),
            format!("Duplicate declaration `{name}`. Rename one declaration."),
        )
    }

    /// Whether something in this file is already called so.
    pub fn taken(&self, name: &str) -> bool {
        self.names.contains(name)
    }

    pub fn names(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.names.iter().copied()
    }

    fn head(&mut self, name: &'a str, span: &Span, reason: bool) -> Result<()> {
        if self.parameters.contains(name) {
            return fail(
                "invalid",
                span.clone(),
                format!("A parameter already uses `{name}`. Rename one of them."),
            );
        }
        if reason && name == "refl" {
            return fail(
                "invalid",
                span.clone(),
                "Rename `refl` to avoid the built-in reflexivity reason.",
            );
        }
        if name == "numbers" && self.numbers {
            let message = "Rename `numbers`. After `by` it means that a line is only calculated";
            return fail("invalid", span.clone(), message);
        }
        self.fresh(name, span)
    }

    /// The whole numbers, in a file that does not use the name otherwise.
    pub fn whole_numbers(&mut self, used: bool) {
        self.names.insert(crate::WHOLE);
        self.sorts.insert(crate::WHOLE);
        self.numbers = used;
    }

    // The type of a numeral or of a term with a sign, none for a comparison.
    fn number(
        &self,
        term: &Term<'a>,
        args: &[Term<'a>],
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Option<Type<'a>>> {
        for arg in args {
            self.check(arg, locals, Some(&Type::whole()), span)?;
        }
        Ok((!term.compares()).then(Type::whole))
    }

    pub fn sort(&mut self, name: &'a str, span: Span) -> Result<()> {
        self.fresh(name, &span)?;
        self.sorts.insert(name);
        Ok(())
    }

    fn known(&self, sort: &Type, span: &Span) -> Result<()> {
        if self.sorts.contains(sort.name) {
            return Ok(());
        }
        fail("invalid", span.clone(), format!("Unknown sort `{sort}`"))
    }

    pub fn symbol(
        &mut self,
        name: &'a str,
        inputs: Vec<Type<'a>>,
        output: Option<Type<'a>>,
        span: Span,
    ) -> Result<()> {
        self.head(name, &span, inputs.is_empty() && output.is_none())?;
        for sort in inputs.iter().chain(&output) {
            self.known(sort, &span)?;
        }
        self.symbols.insert(name, Rank { inputs, output });
        Ok(())
    }

    /// The name and the inputs of a statement. What it says is checked line
    /// by line.
    pub fn statement(&mut self, spec: &Spec<'a>) -> Result<()> {
        self.head(spec.name, &spec.span, spec.params.is_empty())?;
        self.statements.insert(spec.name);
        self.inputs(spec)
    }

    pub fn inputs(&mut self, spec: &Spec<'a>) -> Result<()> {
        let mut locals = BTreeSet::new();
        for param in &spec.params {
            let name = param.name;
            self.known(&param.sort, &spec.span)?;
            if self.names.contains(name) || !locals.insert(name) {
                return fail(
                    "invalid",
                    param.span.clone(),
                    format!("Parameter `{name}` is already in use. Rename the parameter."),
                );
            }
        }
        self.parameters.extend(locals);
        Ok(())
    }

    pub fn formula(
        &self,
        mut formula: &Formula<'a>,
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<()> {
        loop {
            match formula {
                Formula::Atomic(atom) => return self.atom(atom, locals, span),
                Formula::False => return Ok(()),
                Formula::Not(inner) => formula = inner,
                Formula::And(parts) | Formula::Or(parts) => {
                    return parts.iter().try_for_each(|p| self.formula(p, locals, span));
                }
                Formula::Implies(h, tail) | Formula::Iff(h, tail) => {
                    self.formula(h, locals, span)?;
                    formula = tail;
                }
            }
        }
    }

    pub fn check(
        &self,
        term: &Term<'a>,
        locals: &[Parameter<'a>],
        expected: Option<&Type<'a>>,
        span: &Span,
    ) -> Result<()> {
        let actual = self.infer(term, locals, span)?;
        if actual.as_ref() != expected {
            let (wanted, found) = (said(expected), said(actual.as_ref()));
            return fail(
                "invalid",
                span.clone(),
                format!("Expected {wanted}, found {found} in `{term}`"),
            );
        }
        Ok(())
    }

    fn infer(
        &self,
        term: &Term<'a>,
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Option<Type<'a>>> {
        Ok(match &term.args {
            None => {
                let Some(param) = locals.iter().find(|p| p.name == term.name.text()) else {
                    let message = match self.forms.is_part(term.name.text()) {
                        true => format!("`{term}` is a part. Write `{term}(..)` with its value"),
                        false => format!("Unknown parameter `{term}`"),
                    };
                    return fail("invalid", span.clone(), message);
                };
                Some(param.sort.clone())
            }
            Some(args)
                if !term
                    .name
                    .text()
                    .starts_with(|c: char| c.is_alphabetic() || c == '_') =>
            {
                return self.number(term, args, locals, span);
            }
            Some(args) => {
                let Some(rank) = self.symbols.get(term.name.text()) else {
                    if self.forms.is_part(term.name.text()) {
                        return self.part(term, args, locals, span).map(Some);
                    }
                    let message = match self.statements.contains(term.name.text()) {
                        true => format!(
                            "`{}` is a statement, not a predicate. Cite it alone after `by`, as \
                             in `.. by {term}`",
                            term.name
                        ),
                        false => format!("Unknown symbol `{}`", term.name),
                    };
                    return fail("invalid", span.clone(), message);
                };
                arity(term, args.len(), rank.inputs.len(), span)?;
                for (arg, sort) in args.iter().zip(&rank.inputs) {
                    self.check(arg, locals, Some(sort), span)?;
                }
                rank.output.clone()
            }
        })
    }

    // The type of the value says whose part is meant.
    fn part(
        &self,
        term: &Term<'a>,
        args: &[Term<'a>],
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Type<'a>> {
        arity(term, args.len(), 1, span)?;
        let kind = self.infer(&args[0], locals, span)?;
        let name = term.name.text();
        let found = kind.as_ref().and_then(|kind| self.forms.part(kind, name));
        found.cloned().map_or_else(
            || {
                let kind = said(kind.as_ref());
                let message = format!(
                    "`{}` is of type {kind}, which has no part `{name}`",
                    args[0]
                );
                fail("invalid", span.clone(), message)
            },
            Ok,
        )
    }

    /// The type of a term, or none for a predicate.
    pub fn sort_of(
        &self,
        term: &Term<'a>,
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Option<Type<'a>>> {
        self.infer(term, locals, span)
    }

    /// The same for a term that has been checked.
    pub fn kind(&self, term: &Term<'a>, locals: &[Parameter<'a>]) -> Option<Type<'a>> {
        self.sort_of(term, locals, &(0..0)).ok().flatten()
    }

    pub fn atom(&self, atom: &Atom<'a>, locals: &[Parameter<'a>], span: &Span) -> Result<()> {
        match atom {
            Atom::Predicate(term) => self.check(term, locals, None, span),
            Atom::Equal(left, right) => {
                let Some(sort) = self.infer(left, locals, span)? else {
                    return fail(
                        "invalid",
                        span.clone(),
                        "Expected a term on the left of `=`, found a predicate",
                    );
                };
                self.check(right, locals, Some(&sort), span)
            }
            // The other side only repeats the value.
            Atom::Is(value, whole) => {
                let sort = self.infer(value, locals, span)?;
                let form = whole.name.text();
                let known = self.forms.named(form);
                if known.is_none_or(|form| Some(&form.kind) != sort.as_ref()) {
                    let sort = said(sort.as_ref());
                    let message =
                        format!("`{form}` is not a form of {sort}, the type of `{value}`");
                    return fail("invalid", span.clone(), message);
                }
                Ok(())
            }
        }
    }
}

// What stands where a type is expected.
fn said(sort: Option<&Type>) -> String {
    sort.map_or_else(|| "a predicate".to_owned(), ToString::to_string)
}

pub fn arity(term: &Term, got: usize, expected: usize, span: &Span) -> Result<()> {
    if got != expected {
        return fail(
            "invalid",
            span.clone(),
            format!(
                "Expected {expected} {} for `{}`, found {got}",
                if expected == 1 {
                    "argument"
                } else {
                    "arguments"
                },
                term.name
            ),
        );
    }
    Ok(())
}

impl<'a> Formula<'a> {
    pub fn instantiate(
        &self,
        args: &BTreeMap<&str, &Term<'a>>,
        fuel: &mut usize,
        span: &Span,
    ) -> Result<Self> {
        Ok(match self {
            Self::Atomic(atom) => Self::Atomic(atom.instantiate(args, fuel, span)?),
            Self::False => {
                charge(fuel, span)?;
                Self::False
            }
            Self::Not(inner) => {
                charge(fuel, span)?;
                Self::Not(Box::new(inner.instantiate(args, fuel, span)?))
            }
            Self::Or(parts) => Self::Or(
                parts
                    .iter()
                    .map(|p| p.instantiate(args, fuel, span))
                    .collect::<Result<_>>()?,
            ),
            Self::And(parts) => Self::And(
                parts
                    .iter()
                    .map(|p| p.instantiate(args, fuel, span))
                    .collect::<Result<_>>()?,
            ),
            Self::Implies(h, tail) => Self::Implies(
                Box::new(h.instantiate(args, fuel, span)?),
                Box::new(tail.instantiate(args, fuel, span)?),
            ),
            Self::Iff(left, right) => Self::Iff(
                Box::new(left.instantiate(args, fuel, span)?),
                Box::new(right.instantiate(args, fuel, span)?),
            ),
        })
    }
}

impl<'a> Atom<'a> {
    pub fn instantiate(
        &self,
        args: &BTreeMap<&str, &Term<'a>>,
        fuel: &mut usize,
        span: &Span,
    ) -> Result<Self> {
        Ok(match self {
            Self::Predicate(t) => Self::Predicate(t.instantiate(args, fuel, span)?),
            Self::Equal(s, t) => Self::Equal(
                s.instantiate(args, fuel, span)?,
                t.instantiate(args, fuel, span)?,
            ),
            Self::Is(s, t) => Self::Is(
                s.instantiate(args, fuel, span)?,
                t.instantiate(args, fuel, span)?,
            ),
        })
    }
}

impl<'a> Term<'a> {
    pub fn instantiate(
        &self,
        args: &BTreeMap<&str, &Self>,
        fuel: &mut usize,
        span: &Span,
    ) -> Result<Self> {
        if let Some(children) = &self.args {
            charge(fuel, span)?;
            let children = children
                .iter()
                .map(|t| t.instantiate(args, fuel, span))
                .collect::<Result<_>>()?;
            return Ok(Self::call(self.name.clone(), children));
        }
        let Some(value) = args.get(self.name.text()) else {
            return fail(
                "invalid",
                span.clone(),
                format!("Missing argument for `{self}`"),
            );
        };
        value.charge_copy(fuel, span)?;
        Ok((*value).clone())
    }

    fn charge_copy(&self, fuel: &mut usize, span: &Span) -> Result<()> {
        charge(fuel, span)?;
        if let Some(args) = &self.args {
            for child in args {
                child.charge_copy(fuel, span)?;
            }
        }
        Ok(())
    }
}

fn charge(fuel: &mut usize, span: &Span) -> Result<()> {
    if *fuel == 0 {
        return fail("unsupported", span.clone(), "Instantiation limit exceeded");
    }
    *fuel -= 1;
    Ok(())
}
