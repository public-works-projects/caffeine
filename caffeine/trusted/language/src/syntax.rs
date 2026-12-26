use crate::Span;
use crate::types::{Name, Symbol, Type, Word};
use std::cmp::Ordering;
use std::fmt::{self, Display};

#[derive(Clone)]
pub struct Parameter<'a> {
    pub name: &'a str,
    pub sort: Type<'a>,
    pub span: Span,
}

impl<'a> Parameter<'a> {
    pub fn local(&self) -> Term<'a> {
        Term {
            name: Symbol::input(self.name, &self.sort),
            args: None,
            short: None,
        }
    }
}

/// A term. As the reader gives it, its names are bare words. The checker
/// answers with the same term whose names carry their types, and only such
/// a term can be compared with others or reach a rule.
#[derive(Clone)]
pub struct Term<'a, N = Symbol<'a>> {
    pub name: N,
    // None is a local. Even a nullary symbol has an argument list.
    pub args: Option<Vec<Self>>,
    /// The name that a heading gave this part. For display alone: the term
    /// itself says what it stands for.
    pub short: Option<&'a str>,
}

impl<N: PartialEq> PartialEq for Term<'_, N> {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name && self.args == other.args
    }
}

impl<N: Eq> Eq for Term<'_, N> {}

impl<N: PartialOrd> PartialOrd for Term<'_, N> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        (&self.name, &self.args).partial_cmp(&(&other.name, &other.args))
    }
}

impl<N: Ord> Ord for Term<'_, N> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let names = self.name.cmp(&other.name);
        names.then_with(|| self.args.cmp(&other.args))
    }
}

impl<'a, N: Name<'a>> Term<'a, N> {
    pub fn call(name: N, args: Vec<Self>) -> Self {
        Self {
            name,
            args: Some(args),
            short: None,
        }
    }

    /// A comparison of numbers. `=` is not among them.
    pub fn compares(&self) -> bool {
        matches!(self.name.text(), "<=" | ">=" | "<" | ">")
    }

    pub fn part(&self, name: &Symbol<'a>) -> Self {
        Self::call(name.clone().into(), vec![self.clone()])
    }

    /// As it stands in the text, for the reader to put into other terms.
    pub fn bare(&self) -> Term<'a, Word<'a>> {
        let args = self.args.as_ref();
        Term {
            name: Word::from(self.name.text()),
            args: args.map(|args| args.iter().map(Self::bare).collect()),
            short: self.short,
        }
    }

    /// This term and all in it. What a short name stands for is left out.
    pub fn terms<'b>(&'b self, out: &mut Vec<&'b Self>) {
        if self.short.is_none() {
            out.push(self);
            self.args.iter().flatten().for_each(|arg| arg.terms(out));
        }
    }

    pub fn size(&self) -> usize {
        1 + self.args.iter().flatten().map(Self::size).sum::<usize>()
    }

    /// The same term with only those short names that mean something.
    pub fn long(&self, keep: &impl Fn(&str) -> bool) -> Self {
        if self.short.is_some_and(keep) {
            return self.clone();
        }
        let args = self.args.as_ref();
        Self {
            name: self.name.clone(),
            args: args.map(|args| args.iter().map(|arg| arg.long(keep)).collect()),
            short: None,
        }
    }
}

impl<'a, N: Name<'a>> Display for Term<'a, N> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(short) = self.short {
            return out.write_str(short);
        }
        if let Some(args) = &self.args
            && crate::read::number::is_sign(self.name.text())
        {
            return crate::read::number::show(self.name.text(), args, out);
        }
        write!(out, "{}", self.name)?;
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
pub enum Atom<'a, N = Symbol<'a>> {
    Predicate(Term<'a, N>),
    Equal(Term<'a, N>, Term<'a, N>),
    /// `v is A`, with the term `A(p(v), ..)` that v then equals.
    Is(Term<'a, N>, Term<'a, N>),
}

impl<'a, N: Name<'a>> Display for Atom<'a, N> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Predicate(term) => write!(out, "{term}"),
            Self::Equal(left, right) => write!(out, "{left} = {right}"),
            Self::Is(value, whole) => write!(out, "{value} is {}", whole.name),
        }
    }
}

#[derive(Clone, Eq)]
pub enum Formula<'a, N = Symbol<'a>> {
    Atomic(Atom<'a, N>),
    False,
    Not(Box<Self>),
    And(Vec<Self>),
    Or(Vec<Self>),
    Implies(Box<Self>, Box<Self>),
    Iff(Box<Self>, Box<Self>),
}

// Conjunction support ignores parenthesization while replacement walks
// actual grouped subtrees. No other connective is flattened.
impl<'a, N: PartialEq> PartialEq for Formula<'a, N> {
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

impl<N> Formula<'_, N> {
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
}

impl<'a, N: Name<'a>> Formula<'a, N> {
    /// An order that tells formulas apart by their groups too, where `=` says
    /// that `(A and B) and C` and `A and B and C` are the same.
    pub fn grouped_cmp(&self, other: &Self) -> Ordering {
        let place = |formula: &Self| match formula {
            Self::Atomic(_) => 0,
            Self::False => 1,
            Self::Not(_) => 2,
            Self::And(_) => 3,
            Self::Or(_) => 4,
            Self::Implies(..) => 5,
            Self::Iff(..) => 6,
        };
        match (self, other) {
            (Self::Atomic(one), Self::Atomic(two)) => one.cmp(two),
            (Self::Not(one), Self::Not(two)) => one.grouped_cmp(two),
            (Self::And(one), Self::And(two)) | (Self::Or(one), Self::Or(two)) => {
                let parts = one.iter().zip(two).map(|(a, b)| a.grouped_cmp(b));
                let first = { parts }.find(|order| order.is_ne());
                first.unwrap_or_else(|| one.len().cmp(&two.len()))
            }
            (Self::Implies(a, b), Self::Implies(c, d)) | (Self::Iff(a, b), Self::Iff(c, d)) => {
                a.grouped_cmp(c).then_with(|| b.grouped_cmp(d))
            }
            _ => place(self).cmp(&place(other)),
        }
    }

    /// How many formulas and terms it is written with.
    pub fn size(&self) -> usize {
        1 + match self {
            Self::False => 0,
            Self::Atomic(Atom::Predicate(term)) => term.size(),
            Self::Atomic(Atom::Equal(one, other) | Atom::Is(one, other)) => {
                one.size() + other.size()
            }
            Self::Not(inner) => inner.size(),
            Self::And(parts) | Self::Or(parts) => parts.iter().map(Self::size).sum(),
            Self::Implies(one, other) | Self::Iff(one, other) => one.size() + other.size(),
        }
    }

    pub fn predicates<'b>(&'b self, out: &mut Vec<&'b Term<'a, N>>) {
        match self {
            Self::Atomic(Atom::Predicate(term)) => out.push(term),
            Self::Atomic(_) | Self::False => (),
            Self::Not(inner) => inner.predicates(out),
            Self::And(parts) | Self::Or(parts) => {
                parts.iter().for_each(|part| part.predicates(out));
            }
            Self::Implies(left, right) | Self::Iff(left, right) => {
                left.predicates(out);
                right.predicates(out);
            }
        }
    }

    /// All terms, and the predicates with their inputs.
    pub fn terms<'b>(&'b self, out: &mut Vec<&'b Term<'a, N>>) {
        match self {
            Self::Atomic(Atom::Predicate(term)) => term.terms(out),
            Self::Atomic(Atom::Equal(left, right) | Atom::Is(left, right)) => {
                left.terms(out);
                right.terms(out);
            }
            Self::False => (),
            Self::Not(inner) => inner.terms(out),
            Self::And(parts) | Self::Or(parts) => parts.iter().for_each(|part| part.terms(out)),
            Self::Implies(left, right) | Self::Iff(left, right) => {
                left.terms(out);
                right.terms(out);
            }
        }
    }

    pub fn atom(&self) -> Option<&Atom<'a, N>> {
        match self {
            Self::Atomic(atom) => Some(atom),
            _ => None,
        }
    }

    /// The same formula with only those short names that mean something.
    pub fn long(&self, keep: &impl Fn(&str) -> bool) -> Self {
        self.map(&mut |term| term.long(keep))
    }

    /// How many single claims `and` and `implies` hold together here.
    pub fn claims(&self) -> usize {
        match self {
            Self::And(parts) => parts.iter().map(Self::claims).sum(),
            Self::Implies(_, tail) => tail.claims(),
            _ => 1,
        }
    }

    /// As it stands in the text.
    pub fn bare(&self) -> Formula<'a, Word<'a>> {
        self.map(&mut Term::bare)
    }

    /// The same formula with other values.
    pub fn map<M>(&self, each: &mut impl FnMut(&Term<'a, N>) -> Term<'a, M>) -> Formula<'a, M> {
        let mut one = |part: &Self| Box::new(part.map(each));
        match self {
            Self::Atomic(atom) => Formula::Atomic(match atom {
                Atom::Predicate(term) => Atom::Predicate(each(term)),
                Atom::Equal(left, right) => Atom::Equal(each(left), each(right)),
                Atom::Is(value, whole) => Atom::Is(each(value), each(whole)),
            }),
            Self::False => Formula::False,
            Self::Not(inner) => Formula::Not(one(inner)),
            Self::And(parts) => Formula::And(parts.iter().map(|part| part.map(each)).collect()),
            Self::Or(parts) => Formula::Or(parts.iter().map(|part| part.map(each)).collect()),
            Self::Implies(head, tail) => Formula::Implies(one(head), one(tail)),
            Self::Iff(left, right) => Formula::Iff(one(left), one(right)),
        }
    }

    fn relation_operand(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Implies(..) | Self::Iff(..) => write!(out, "({self})"),
            _ => write!(out, "{self}"),
        }
    }
}

impl<'a, N: Name<'a>> Display for Formula<'a, N> {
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

#[derive(Clone)]
pub struct Spec<'a, N = Symbol<'a>> {
    pub name: &'a str,
    pub params: Vec<Parameter<'a>>,
    pub statement: Formula<'a, N>,
    pub span: Span,
    pub head_span: Span,
    pub statement_span: Span,
    pub conclusion_span: Span,
}

impl<'a> Spec<'a> {
    // The finder leaves identity goals whole. They close by themselves.
    pub fn goal(&self) -> &Formula<'a> {
        match &self.statement {
            Formula::Implies(_, tail) if self.statement.lem_pivot().is_none() => tail,
            _ => &self.statement,
        }
    }
}

/// A reason about whole numbers: what is done, with which facts, and the
/// term after the second `by`. As it was written.
#[derive(Clone)]
pub struct Counting<'a> {
    pub word: &'static str,
    pub facts: Vec<Formula<'a, Word<'a>>>,
    pub by: Option<Term<'a, Word<'a>>>,
}

impl Display for Counting<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.word)?;
        match self.facts.as_slice() {
            [] => (),
            [one] => write!(out, " {one}")?,
            _ => write!(out, " {}", Formula::And(self.facts.clone()))?,
        }
        match &self.by {
            Some(by) if self.facts.is_empty() => write!(out, " {by}"),
            Some(by) => write!(out, " by {by}"),
            None => Ok(()),
        }
    }
}

/// A line as it was written.
#[derive(Clone)]
pub enum Line<'a> {
    Count(Formula<'a, Word<'a>>, Counting<'a>, Span),
    Assume(Formula<'a, Word<'a>>),
    Unrestrict(Formula<'a, Word<'a>>),
    Unpack(Formula<'a, Word<'a>>),
    By(Formula<'a, Word<'a>>, Formula<'a, Word<'a>>, Span),
    Close,
}

impl Line<'_> {
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Assume(_) => "assume",
            Self::Close => "done",
            _ => "line",
        }
    }
}
