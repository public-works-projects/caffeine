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

pub(crate) struct Spec<'a> {
    pub name: &'a str,
    pub params: Vec<Parameter<'a>>,
    pub premise: Option<Atom<'a>>,
    pub conclusion: Atom<'a>,
    pub span: Span,
    pub statement_span: Span,
    pub conclusion_span: Span,
}

impl Display for Spec<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(premise) = &self.premise {
            write!(out, "{premise} implies ")?;
        }
        write!(out, "{}", self.conclusion)
    }
}

pub(crate) enum Line<'a> {
    Assume(Atom<'a>),
    By(Atom<'a>, Atom<'a>),
    Close,
}
