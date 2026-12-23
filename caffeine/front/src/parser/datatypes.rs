//! Constructor spellings and instantiated field sorts used by source sugar.
//! The kernel validates the datatype and each application independently.
use caffeine_kernel::syntax::{Applied, Constructor, Decl, DeclKind};
use std::{borrow::Cow, collections::BTreeMap};

pub(super) struct Datatype<'a> {
    constructors: &'a [Constructor],
    formals: &'a [String],
    args: Vec<&'a str>,
}

impl<'a> Datatype<'a> {
    pub(super) fn new(decl: &'a Decl, sort: &'a str) -> Option<Self> {
        let DeclKind::Data(constructors) = &decl.kind else {
            return None;
        };
        let sort = Applied::parse(sort)?;
        if sort.head != decl.name || sort.args.len() != decl.sort_params.len() {
            return None;
        }
        Some(Self {
            constructors,
            formals: &decl.sort_params,
            args: sort.args,
        })
    }

    pub(super) fn fields(&self, bare_constructor: &str) -> Option<Cow<'a, [String]>> {
        let ctor = self
            .constructors
            .iter()
            .find(|ctor| ctor.name == bare_constructor)?;
        if self.args.is_empty() {
            return Some(Cow::Borrowed(&ctor.fields));
        }
        let actuals: BTreeMap<_, _> = self
            .formals
            .iter()
            .map(String::as_str)
            .zip(self.args.iter().copied())
            .collect();
        ctor.fields
            .iter()
            .map(|field| Applied::substitute(field, &actuals))
            .collect::<Option<Vec<_>>>()
            .map(Cow::Owned)
    }

    pub(super) fn term_fields(&self, constructor: &str) -> Option<Cow<'a, [String]>> {
        let constructor = Applied::parse(constructor)?;
        (constructor.args == self.args).then(|| self.fields(constructor.head))?
    }
}
