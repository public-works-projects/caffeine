//! R-STEPS-01. Sorted terms and capture-free simultaneous specialization.
//! [PopescuRosu2015] Popescu and Roșu, Term-Generic Logic, §2.3, Lemma 2.7(1–2).
//! The fragment has only header binders. An actual belongs to the caller's
//! context, so substitution never descends into an inserted term.
use crate::forms::Forms;
use crate::syntax::{Atom, Formula, Parameter, Spec, Term};
use crate::types::{Name, Symbol, Type};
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

// A checked term and its type, which is none for a predicate.
type Known<'a> = (Term<'a>, Option<Type<'a>>);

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

    // A numeral or a term with a sign, which has no type if it compares.
    fn number<N: Name<'a>>(
        &self,
        term: &Term<'a, N>,
        args: &[Term<'a, N>],
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Known<'a>> {
        let args = args.iter();
        let args = args.map(|arg| self.check(arg, locals, Some(&Type::whole()), span));
        let found = Term::call(
            Symbol::plain(term.name.text()),
            args.collect::<Result<_>>()?,
        );
        Ok((found, (!term.compares()).then(Type::whole)))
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
    pub fn statement<N>(&mut self, spec: &Spec<'a, N>) -> Result<()> {
        self.head(spec.name, &spec.span, spec.params.is_empty())?;
        self.statements.insert(spec.name);
        self.inputs(spec)
    }

    pub fn inputs<N>(&mut self, spec: &Spec<'a, N>) -> Result<()> {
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

    /// The formula with the types of all its names, if they fit.
    pub fn formula<N: Name<'a>>(
        &self,
        formula: &Formula<'a, N>,
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Formula<'a>> {
        let one = |part| self.formula(part, locals, span).map(Box::new);
        let all = |parts: &[_]| {
            let parts = parts.iter().map(|part| self.formula(part, locals, span));
            parts.collect::<Result<Vec<_>>>()
        };
        Ok(match formula {
            Formula::Atomic(atom) => Formula::Atomic(self.atom(atom, locals, span)?),
            Formula::False => Formula::False,
            Formula::Not(inner) => Formula::Not(one(inner)?),
            Formula::And(parts) => Formula::And(all(parts)?),
            Formula::Or(parts) => Formula::Or(all(parts)?),
            Formula::Implies(head, tail) => Formula::Implies(one(head)?, one(tail)?),
            Formula::Iff(left, right) => Formula::Iff(one(left)?, one(right)?),
        })
    }

    /// The term with the types of all its names, if it has this type. None is
    /// that of a predicate.
    pub fn check<N: Name<'a>>(
        &self,
        term: &Term<'a, N>,
        locals: &[Parameter<'a>],
        expected: Option<&Type<'a>>,
        span: &Span,
    ) -> Result<Term<'a>> {
        let (found, actual) = self.sort_of(term, locals, span)?;
        if actual.as_ref() != expected {
            let (wanted, found) = (said(expected), said(actual.as_ref()));
            return fail(
                "invalid",
                span.clone(),
                format!("Expected {wanted}, found {found} in `{term}`"),
            );
        }
        Ok(found)
    }

    /// The term with the types of all its names, and its own type.
    pub fn sort_of<N: Name<'a>>(
        &self,
        term: &Term<'a, N>,
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Known<'a>> {
        let (found, sort) = self.infer(term, locals, span)?;
        let short = term.short;
        Ok((Term { short, ..found }, sort))
    }

    fn infer<N: Name<'a>>(
        &self,
        term: &Term<'a, N>,
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Known<'a>> {
        Ok(match &term.args {
            None => {
                let Some(param) = locals.iter().find(|p| p.name == term.name.text()) else {
                    let message = match self.forms.is_part(term.name.text()) {
                        true => format!("`{term}` is a part. Write `{term}(..)` with its value"),
                        false => format!("Unknown parameter `{term}`"),
                    };
                    return fail("invalid", span.clone(), message);
                };
                (param.local(), Some(param.sort.clone()))
            }
            Some(args) if !named(term.name.text()) => {
                return self.number(term, args, locals, span);
            }
            Some(args) => {
                let Some(rank) = self.symbols.get(term.name.text()) else {
                    if self.forms.is_part(term.name.text()) {
                        return self.part(term, args, locals, span);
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
                let args = args.iter().zip(&rank.inputs);
                let args = args.map(|(arg, sort)| self.check(arg, locals, Some(sort), span));
                let name = Symbol::plain(term.name.text());
                let found = Term::call(name, args.collect::<Result<_>>()?);
                (found, rank.output.clone())
            }
        })
    }

    // The type of the value says whose part is meant.
    fn part<N: Name<'a>>(
        &self,
        term: &Term<'a, N>,
        args: &[Term<'a, N>],
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Known<'a>> {
        arity(term, args.len(), 1, span)?;
        let (value, kind) = self.sort_of(&args[0], locals, span)?;
        let name = term.name.text();
        let found = kind.as_ref().and_then(|kind| self.forms.part(kind, name));
        let Some((part, sort)) = found else {
            let kind = said(kind.as_ref());
            let message = format!("`{value}` is of type {kind}, which has no part `{name}`");
            return fail("invalid", span.clone(), message);
        };
        Ok((value.part(part), Some(sort.clone())))
    }

    /// The type of a term that has been checked, or none for a predicate.
    pub fn kind(&self, term: &Term<'a>) -> Option<Type<'a>> {
        let name = term.name.text();
        let Some(args) = &term.args else {
            return term.name.types().first().cloned();
        };
        if !named(name) {
            return (!term.compares()).then(Type::whole);
        }
        match self.symbols.get(name) {
            Some(rank) => rank.output.clone(),
            None => {
                let value = self.kind(args.first()?)?;
                self.forms.part(&value, name).map(|part| part.1.clone())
            }
        }
    }

    /// Whether this checked term is a whole number.
    pub fn is_whole(&self, term: &Term<'a>) -> bool {
        self.kind(term).is_some_and(|kind| kind.is_whole())
    }

    fn atom<N: Name<'a>>(
        &self,
        atom: &Atom<'a, N>,
        locals: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Atom<'a>> {
        Ok(match atom {
            Atom::Predicate(term) => Atom::Predicate(self.check(term, locals, None, span)?),
            Atom::Equal(left, right) => {
                let (left, Some(sort)) = self.sort_of(left, locals, span)? else {
                    return fail(
                        "invalid",
                        span.clone(),
                        "Expected a term on the left of `=`, found a predicate",
                    );
                };
                Atom::Equal(left, self.check(right, locals, Some(&sort), span)?)
            }
            // The other side only repeats the value.
            Atom::Is(value, whole) => {
                let (value, sort) = self.sort_of(value, locals, span)?;
                let form = whole.name.text();
                let known = self.forms.named(form);
                let Some(form) = known.filter(|form| Some(&form.kind) == sort.as_ref()) else {
                    let sort = said(sort.as_ref());
                    let message =
                        format!("`{form}` is not a form of {sort}, the type of `{value}`");
                    return fail("invalid", span.clone(), message);
                };
                let whole = Forms::whole(form, &value);
                Atom::Is(value, whole)
            }
        })
    }
}

// Whether this is a name, and no sign or numeral.
fn named(name: &str) -> bool {
    name.starts_with(|c: char| c.is_alphabetic() || c == '_')
}

// What stands where a type is expected.
fn said(sort: Option<&Type>) -> String {
    sort.map_or_else(|| "a predicate".to_owned(), ToString::to_string)
}

pub fn arity<'a>(
    term: &Term<'a, impl Name<'a>>,
    got: usize,
    expected: usize,
    span: &Span,
) -> Result<()> {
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
