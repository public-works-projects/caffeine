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
        if let Some(args) = &self.args
            && !args.is_empty()
        {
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

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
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

#[derive(Clone, Eq)]
pub enum Formula<'a> {
    Atomic(Atom<'a>),
    False,
    Not(Box<Self>),
    And(Vec<Self>),
    Or(Vec<Self>),
    Implies(Box<Self>, Box<Self>),
    Iff(Box<Self>, Box<Self>),
}

// Conjunction support ignores parenthesization while replacement walks
// actual grouped subtrees. No other connective is flattened.
impl PartialEq for Formula<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Atomic(a), Self::Atomic(b)) => a == b,
            (Self::False, Self::False) => true,
            (Self::Not(a), Self::Not(b)) => a == b,
            (Self::And(_), Self::And(_)) => self.parts() == other.parts(),
            (Self::Or(a), Self::Or(b)) => a == b,
            (Self::Iff(a, b), Self::Iff(c, d)) | (Self::Implies(a, b), Self::Implies(c, d)) => {
                a == c && b == d
            }
            _ => false,
        }
    }
}

impl<'a> Formula<'a> {
    // R-STEPS-06. [Gentzen1935I] Untersuchungen über das logische
    // Schließen I, §II.2.21. Flatten conjunction only at the current
    // boundary. In particular, never expose an implication's conclusion.
    pub fn parts(&self) -> Vec<&Self> {
        let mut parts = vec![];
        self.collect_parts(&mut parts);
        parts
    }

    fn collect_parts<'b>(&'b self, out: &mut Vec<&'b Self>) {
        if let Self::And(parts) = self {
            for part in parts {
                part.collect_parts(out);
            }
        } else {
            out.push(self);
        }
    }

    pub(crate) fn condition(&self) -> bool {
        match self {
            Self::And(v) | Self::Or(v) => v.iter().all(Self::condition),
            Self::Iff(left, right) => left.condition() && right.condition(),
            Self::Not(inner) => inner.condition(),
            Self::Atomic(_) | Self::False => true,
            Self::Implies(..) => false,
        }
    }

    pub fn atom(&self) -> Option<&Atom<'a>> {
        match self {
            Self::Atomic(atom) => Some(atom),
            _ => None,
        }
    }

    fn relation_operand(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Implies(..) | Self::Iff(..) => write!(out, "({self})"),
            _ => write!(out, "{self}"),
        }
    }
}

impl Display for Formula<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Atomic(atom) => write!(out, "{atom}"),
            Self::False => out.write_str("false"),
            Self::Not(inner) => match inner.as_ref() {
                Self::Atomic(_) | Self::False | Self::Not(_) => write!(out, "not {inner}"),
                _ => write!(out, "not ({inner})"),
            },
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
                    if matches!(part, Self::Or(_))
                        || matches!((self, part), (Self::And(_), Self::And(_)))
                    {
                        write!(out, "({part})")?;
                    } else {
                        part.relation_operand(out)?;
                    }
                }
                Ok(())
            }
            Self::Implies(h, tail) => {
                h.relation_operand(out)?;
                if matches!(tail.as_ref(), Self::Atomic(_) | Self::False | Self::Not(_)) {
                    write!(out, " implies {tail}")
                } else {
                    write!(out, " implies ({tail})")
                }
            }
            Self::Iff(left, right) => {
                left.relation_operand(out)?;
                out.write_str(" iff ")?;
                right.relation_operand(out)
            }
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
    // The finder leaves identity goals whole because they cannot be opened.
    pub fn goal(&self) -> &Formula<'a> {
        match &self.statement {
            Formula::Implies(_, tail) if self.statement.lem_pivot().is_none() => tail,
            _ => &self.statement,
        }
    }
}

pub(crate) enum Line<'a> {
    Assume(Formula<'a>),
    Unrestrict(Formula<'a>),
    Unpack(Formula<'a>),
    By(Formula<'a>, Formula<'a>, Span),
    Close,
}
