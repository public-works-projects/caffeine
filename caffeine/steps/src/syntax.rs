use crate::Span;
use std::fmt::{self, Display};

pub struct Parameter<'a> {
    pub name: &'a str,
    pub sort: &'a str,
    pub span: Span,
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub struct Term<'a> {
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

#[derive(Clone, Eq, PartialEq)]
pub enum Atom<'a> {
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

#[derive(Clone, Eq, PartialEq)]
pub enum Formula<'a> {
    Atomic(Atom<'a>),
    And(Vec<Self>),
    Or(Vec<Self>),
    Implies(Box<Self>, Box<Self>),
}

impl<'a> Formula<'a> {
    // R-STEPS-06. [Gentzen1935I] Untersuchungen über das logische
    // Schließen I, §II.2.21. Flatten conjunction only at the current
    // boundary. In particular, never expose an implication's conclusion.
    pub fn parts(&self) -> &[Self] {
        match self {
            Self::And(parts) => parts,
            _ => std::slice::from_ref(self),
        }
    }

    pub(crate) fn condition(&self) -> bool {
        match self {
            Self::And(v) | Self::Or(v) => v.iter().all(Self::condition),
            Self::Atomic(_) => true,
            Self::Implies(..) => false,
        }
    }

    pub fn atom(&self) -> Option<&Atom<'a>> {
        match self {
            Self::Atomic(atom) => Some(atom),
            Self::Or(_) | Self::And(_) | Self::Implies(..) => None,
        }
    }
}

impl Display for Formula<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Atomic(atom) => write!(out, "{atom}"),
            Self::And(parts) | Self::Or(parts) => {
                let sep = if matches!(self, Self::And(_)) {
                    " and "
                } else {
                    " or "
                };
                for (i, part) in parts.iter().enumerate() {
                    if i > 0 {
                        out.write_str(sep)?;
                    }
                    if matches!(part, Self::Implies(..) | Self::Or(_)) {
                        write!(out, "({part})")?;
                    } else {
                        write!(out, "{part}")?;
                    }
                }
                Ok(())
            }
            Self::Implies(h, tail) if tail.atom().is_some() => write!(out, "{h} implies {tail}"),
            Self::Implies(h, tail) => write!(out, "{h} implies ({tail})"),
        }
    }
}

pub struct Spec<'a> {
    pub name: &'a str,
    pub params: Vec<Parameter<'a>>,
    pub statement: Formula<'a>,
    pub span: Span,
    pub head_span: Span,
    pub statement_span: Span,
    pub conclusion_span: Span,
}

impl<'a> Spec<'a> {
    // Only the outermost condition is opened by assume in this trial.
    pub fn goal(&self) -> &Formula<'a> {
        match &self.statement {
            Formula::Atomic(_) | Formula::And(_) | Formula::Or(_) => &self.statement,
            Formula::Implies(_, tail) => tail,
        }
    }
}

pub(crate) enum Line<'a> {
    Assume(Formula<'a>),
    By(Formula<'a>, Formula<'a>),
    Close,
}
