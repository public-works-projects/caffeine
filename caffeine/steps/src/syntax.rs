use crate::Span;
use std::fmt::{self, Display};

pub(crate) struct Parameter<'a> {
    pub name: &'a str,
    pub sort: &'a str,
    pub span: Span,
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct Term<'a> {
    pub name: &'a str,
    // None is a local. Even a nullary symbol has an argument list.
    pub args: Option<Vec<Self>>,
}

impl Display for Term<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.name)?;
        if let Some(args) = &self.args {
            out.write_str("(")?;
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.write_str(", ")?;
                }
                write!(out, "{arg}")?;
            }
            out.write_str(")")?;
        }
        Ok(())
    }
}

#[derive(Eq, PartialEq)]
pub(crate) enum Atom<'a> {
    Predicate(Term<'a>),
    Equal(Term<'a>, Term<'a>),
}

impl Display for Atom<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Predicate(term) => write!(out, "{term}"),
            Self::Equal(left, right) => write!(out, "{left} = {right}"),
        }
    }
}

#[derive(Eq, PartialEq)]
pub(crate) enum Formula<'a> {
    Atomic(Atom<'a>),
    Implies(Atom<'a>, Box<Self>),
}

impl<'a> Formula<'a> {
    pub fn atom(&self) -> Option<&Atom<'a>> {
        match self {
            Self::Atomic(atom) => Some(atom),
            Self::Implies(..) => None,
        }
    }
}

impl Display for Formula<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Atomic(atom) => write!(out, "{atom}"),
            Self::Implies(h, tail) if tail.atom().is_some() => write!(out, "{h} implies {tail}"),
            Self::Implies(h, tail) => write!(out, "{h} implies ({tail})"),
        }
    }
}

pub(crate) struct Spec<'a> {
    pub name: &'a str,
    pub params: Vec<Parameter<'a>>,
    pub statement: Formula<'a>,
    pub span: Span,
    pub statement_span: Span,
    pub conclusion_span: Span,
}

impl<'a> Spec<'a> {
    // Only the outermost condition is opened by assume in this trial.
    pub fn goal(&self) -> &Formula<'a> {
        match &self.statement {
            Formula::Atomic(_) => &self.statement,
            Formula::Implies(_, tail) => tail,
        }
    }
}

pub(crate) enum Line<'a> {
    Assume(Atom<'a>),
    By(Formula<'a>, Formula<'a>),
    Close,
}
