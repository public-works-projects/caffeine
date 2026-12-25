//! What the `data` declarations of a file say. A form such as `Cons` is an
//! ordinary function to everything but this table. A part such as `head` is
//! a function of one value, and the type of that value says whose part.
//! Local derivation. Types stay apart although they share part names: every
//! term has one type, so equal terms never mix the parts of two types.
use crate::syntax::{Atom, Formula, Term};
use std::collections::BTreeMap;

pub(crate) struct Form<'a> {
    pub name: &'a str,
    pub kind: &'a str,
    // Each part with its type.
    pub parts: Vec<(&'a str, &'a str)>,
}

#[derive(Default)]
pub(crate) struct Forms<'a> {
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

    pub fn add(&mut self, form: Form<'a>) {
        self.kinds.entry(form.kind).or_default().push(form.name);
        self.forms.insert(form.name, form);
    }

    pub fn named(&self, name: &str) -> Option<&Form<'a>> {
        self.forms.get(name)
    }

    /// The form that a term is written in.
    pub fn of(&self, term: &Term<'a>) -> Option<&Form<'a>> {
        term.args.as_ref().and_then(|_| self.named(term.name))
    }

    pub fn is_kind(&self, kind: &str) -> bool {
        self.kinds.contains_key(kind)
    }

    /// The forms of a type, as declared.
    pub fn of_kind(&self, kind: &str) -> impl Iterator<Item = &Form<'a>> {
        let names = self.kinds.get(kind).into_iter().flatten();
        names.map(|name| &self.forms[name])
    }

    pub fn is_part(&self, name: &str) -> bool {
        let mut parts = self.forms.values().flat_map(|form| &form.parts);
        parts.any(|part| part.0 == name)
    }

    /// The type of a part, if this type has it.
    pub fn part(&self, kind: &str, name: &str) -> Option<&'a str> {
        let mut parts = self.of_kind(kind).flat_map(|form| &form.parts);
        parts.find(|part| part.0 == name).map(|part| part.1)
    }

    /// `A(p(v), ..)` for the form A.
    pub fn whole(form: &Form<'a>, value: &Term<'a>) -> Term<'a> {
        let parts = form.parts.iter();
        Term::call(form.name, parts.map(|part| value.part(part.0)).collect())
    }

    /// The formula `v is A`.
    pub fn test(form: &Form<'a>, value: &Term<'a>) -> Formula<'a> {
        Formula::Atomic(Atom::Is(value.clone(), Self::whole(form, value)))
    }

    /// The types with no way to build a first element. Local derivation: a
    /// type leaves the list once all parts of one of its forms can be built,
    /// so what stays needs itself. A plain sort is taken to have an element.
    pub fn without_first(&self) -> Vec<&'a str> {
        let mut open: Vec<_> = self.kinds.keys().copied().collect();
        loop {
            let before = open.len();
            let built = |kind: &str| {
                self.of_kind(kind)
                    .any(|form| form.parts.iter().all(|part| !open.contains(&part.1)))
            };
            let next: Vec<_> = open.iter().copied().filter(|kind| !built(kind)).collect();
            open = next;
            if open.len() == before {
                return open;
            }
        }
    }
}
