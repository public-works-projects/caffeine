//! What the `data` declarations of a file say. A form such as `Cons` is an
//! ordinary function to everything but this table. A part such as `head` is
//! a function of one value, and the type of that value says whose part.
//! Local derivation. Types stay apart although they share part names: every
//! term has one type, so equal terms never mix the parts of two types.
//! Compare [ReynoldsEtAl2018] A. Reynolds et al., Datatypes with Shared
//! Selectors (2018), §3.1. DOI 10.1007/978-3-319-94205-6_39. One part
//! function serves several forms of a type. There it is chosen by type and
//! position. Here it is the name the author wrote, with one type for each
//! name.
use crate::syntax::{Atom, Formula, Term};
use crate::types::{Symbol, Type};
use std::collections::BTreeMap;

/// One form of a type, with the names of its parts as they are at that type.
pub struct Form<'a> {
    pub name: Symbol<'a>,
    pub kind: Type<'a>,
    // Each part with its type.
    pub parts: Vec<(Symbol<'a>, Type<'a>)>,
}

#[derive(Default)]
pub struct Forms<'a> {
    forms: BTreeMap<&'a str, Form<'a>>,
    kinds: BTreeMap<&'a str, Vec<&'a str>>,
}

impl<'a> Forms<'a> {
    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    pub fn declare(&mut self, kind: &'a str) {
        self.kinds.entry(kind).or_default();
    }

    pub fn add(&mut self, name: &'a str, kind: &'a str, parts: Vec<(&'a str, Type<'a>)>) {
        self.kinds.entry(kind).or_default().push(name);
        let parts = parts.into_iter();
        let form = Form {
            name: Symbol::written(name),
            kind: Type::plain(kind),
            parts: parts
                .map(|part| (Symbol::written(part.0), part.1))
                .collect(),
        };
        self.forms.insert(name, form);
    }

    pub fn named(&self, name: &str) -> Option<&Form<'a>> {
        self.forms.get(name)
    }

    /// The form of this name, at its types.
    pub fn form(&self, name: &Symbol<'a>) -> Option<&Form<'a>> {
        self.named(name.text())
    }

    /// The form that a term is written in.
    pub fn of(&self, term: &Term<'a>) -> Option<&Form<'a>> {
        term.args.as_ref().and_then(|_| self.form(&term.name))
    }

    pub fn is_type(&self, name: &str) -> bool {
        self.kinds.contains_key(name)
    }

    pub fn is_kind(&self, kind: &Type) -> bool {
        self.kinds.contains_key(kind.name)
    }

    /// The forms of a type, as declared.
    pub fn of_kind(&self, kind: &Type) -> impl Iterator<Item = &Form<'a>> {
        let names = self.kinds.get(kind.name).into_iter().flatten();
        names.map(|name| &self.forms[name])
    }

    pub fn is_part(&self, name: &str) -> bool {
        let mut parts = self.forms.values().flat_map(|form| &form.parts);
        parts.any(|part| part.0.text() == name)
    }

    /// The type of a part, if this type has it.
    pub fn part(&self, kind: &Type, name: &str) -> Option<&Type<'a>> {
        let mut parts = self.of_kind(kind).flat_map(|form| &form.parts);
        parts.find(|part| part.0.text() == name).map(|part| &part.1)
    }

    /// `A(p(v), ..)` for the form A.
    pub fn whole(form: &Form<'a>, value: &Term<'a>) -> Term<'a> {
        let parts = form.parts.iter();
        let parts = parts.map(|part| value.part(&part.0)).collect();
        Term::call(form.name.clone(), parts)
    }

    /// The formula `v is A`.
    pub fn test(form: &Form<'a>, value: &Term<'a>) -> Formula<'a> {
        Formula::Atomic(Atom::Is(value.clone(), Self::whole(form, value)))
    }

    /// Added to a message about a formula that no value can meet: one side
    /// of an equation is written as a part of the other.
    pub fn hint(&self, formula: &Formula<'a>) -> &'static str {
        let circle = formula.parts().iter().any(|part| match part {
            Formula::Atomic(Atom::Equal(left, right)) => {
                left != right && (self.within(left, right) || self.within(right, left))
            }
            _ => false,
        });
        match circle {
            true => ". A value cannot be a part of itself",
            false => "",
        }
    }

    fn within(&self, part: &Term<'a>, whole: &Term<'a>) -> bool {
        let mut args = whole.args.iter().flatten();
        part == whole || self.of(whole).is_some() && args.any(|arg| self.within(part, arg))
    }

    /// The types with no first element. [BarrettEtAl2007] §2.1 asks for the
    /// same: a type is well-founded if some term without variables has it. A
    /// plain sort is taken to have one. The loop is local: a type leaves the
    /// list once all parts of one of its forms can be built.
    pub fn without_first(&self) -> Vec<&'a str> {
        let mut open: Vec<_> = self.kinds.keys().copied().collect();
        loop {
            let before = open.len();
            let built = |kind: &'a str| {
                self.of_kind(&Type::plain(kind))
                    .any(|form| form.parts.iter().all(|part| !open.contains(&part.1.name)))
            };
            let next: Vec<_> = open.iter().copied().filter(|kind| !built(kind)).collect();
            open = next;
            if open.len() == before {
                return open;
            }
        }
    }
}
