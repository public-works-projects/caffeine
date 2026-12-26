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

/// The name of a term, with the types that it is used at. Two of them are the
/// same only if the types are, so nobody outside can make one without them.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub struct Symbol<'a> {
    text: &'a str,
    types: Option<Rc<[Type<'a>]>>,
}

impl<'a> Symbol<'a> {
    /// The name of an input. It has its one type from where it is declared.
    pub fn input(name: &'a str) -> Self {
        Self {
            text: name,
            types: None,
        }
    }

    /// A sign that is no name in any file.
    pub fn sign(sign: &'static str) -> Self {
        Self::input(sign)
    }

    /// A number as it is written.
    pub fn numeral(digits: &'a str) -> Self {
        debug_assert!(digits.bytes().all(|digit| digit.is_ascii_digit()));
        Self::input(digits)
    }

    /// As it stands in the text. Whoever checks the term knows the types.
    pub(crate) fn written(name: &'a str) -> Self {
        Self::input(name)
    }

    /// The word alone. Two terms with the same word can differ.
    pub fn text(&self) -> &'a str {
        self.text
    }
}

impl Display for Symbol<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.text)
    }
}
