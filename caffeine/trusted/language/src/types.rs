//! Types and the names of functions, forms and parts. A name that is used
//! at some types carries them, so `Nil` as a list of N and `Nil` as a list of
//! Q are never one term: equalities about the one would count for the other.
//! Where a term is built from parts of others, its name comes from a term, or
//! from the forms of a type, and never from a bare word.
use std::fmt::{self, Display};
use std::rc::Rc;

/// A type with those that its parameters stand for.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Type<'a> {
    pub name: &'a str,
    pub args: Vec<Self>,
}

impl<'a> Type<'a> {
    /// A type without parameters.
    pub fn plain(name: &'a str) -> Self {
        Self { name, args: vec![] }
    }

    pub fn whole() -> Self {
        Self::plain(crate::WHOLE)
    }

    pub fn is_whole(&self) -> bool {
        self.name == crate::WHOLE
    }
}

impl Display for Type<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.name)?;
        for (at, arg) in self.args.iter().enumerate() {
            write!(out, "{}{arg}", if at == 0 { "[" } else { ", " })?;
        }
        out.write_str(if self.args.is_empty() { "" } else { "]" })
    }
}

/// What stands where a term has its name.
pub trait Name<'a>: Clone + Ord + Display + From<Symbol<'a>> {
    /// The word alone. Two terms with the same word can differ.
    fn text(&self) -> &'a str;
}

/// A name as it stands in the text. It says nothing about types, so it may
/// only be read, shown and checked.
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub struct Word<'a>(&'a str);

impl<'a> Word<'a> {
    pub fn text(&self) -> &'a str {
        self.0
    }
}

impl<'a> From<&'a str> for Word<'a> {
    fn from(text: &'a str) -> Self {
        Self(text)
    }
}

impl<'a> From<Symbol<'a>> for Word<'a> {
    fn from(symbol: Symbol<'a>) -> Self {
        Self(symbol.text)
    }
}

impl Display for Word<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.0)
    }
}

impl<'a> Name<'a> for Word<'a> {
    fn text(&self) -> &'a str {
        self.0
    }
}

/// The name of a term, with the types that it is used at, or with its own type
/// if it is an input. Two of them are the same only if the types are, so
/// nobody can make one without them. An equation needs no type then: each of
/// its sides has one.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub struct Symbol<'a> {
    text: &'a str,
    types: Option<Rc<[Type<'a>]>>,
}

impl<'a> Symbol<'a> {
    /// The name of an input, with its type.
    pub fn input(name: &'a str, sort: &Type<'a>) -> Self {
        Self {
            text: name,
            types: Some([sort.clone()].into()),
        }
    }

    /// A name that is used at no types, such as that of a statement.
    pub fn plain(name: &'a str) -> Self {
        Self {
            text: name,
            types: None,
        }
    }

    /// A sign that is no name in any file.
    pub fn sign(sign: &'static str) -> Self {
        Self::plain(sign)
    }

    /// A number as it is written.
    pub fn numeral(digits: &'a str) -> Self {
        debug_assert!(digits.bytes().all(|digit| digit.is_ascii_digit()));
        Self::plain(digits)
    }

    /// The types that it is used at, or the type of an input.
    pub fn types(&self) -> &[Type<'a>] {
        self.types.as_deref().unwrap_or_default()
    }

    /// The word alone, as for every name.
    pub fn text(&self) -> &'a str {
        self.text
    }
}

impl<'a> Name<'a> for Symbol<'a> {
    fn text(&self) -> &'a str {
        self.text
    }
}

impl Display for Symbol<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.text)
    }
}
