//! How a reply says each postulate was written. No language logic here.

use std::collections::HashMap;

/// How a postulate was written. The two have the same force; the text's
/// author tells by them a rule of the world from a claim taken on trust.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Form {
    /// `postulate spec name(...) { ... }`, in one go.
    Inline,
    /// `spec name(...) { ... }` and, apart from it, `postulate name`.
    Separate,
    /// The reply does not say, or says a word this reader does not know.
    Untold,
}

impl Form {
    /// What a list of postulates of this form is headed, and what one spec
    /// is said to do with them.
    pub fn words(self) -> (&'static str, &'static str) {
        match self {
            Self::Inline => ("Rules of the world (assumed", "rules of the world:"),
            Self::Separate => ("Taken on trust (assumed", "taken on trust:"),
            Self::Untold => ("Assumptions (postulates", "assumes"),
        }
    }

    /// How the text wrote them, in plain words.
    pub fn written(self) -> &'static str {
        match self {
            Self::Inline => "written in one go: postulate spec name",
            Self::Separate => "written apart: spec name, then postulate name",
            Self::Untold => "postulate",
        }
    }
}

/// The names by the form each was written in, in the order above, each
/// group in the order given; no group is empty. Only the names given are
/// grouped: the map says how each was written, not what is assumed.
pub fn by_form<'a>(
    forms: Option<&HashMap<String, String>>,
    names: &'a [String],
) -> Vec<(Form, Vec<&'a str>)> {
    let form = |name: &str| match forms?.get(name)?.as_str() {
        "inline" => Some(Form::Inline),
        "separate" => Some(Form::Separate),
        _ => None,
    };
    let mut groups: Vec<(Form, Vec<&str>)> = Vec::new();
    for name in names {
        let form = form(name).unwrap_or(Form::Untold);
        match groups.iter_mut().find(|group| group.0 == form) {
            Some(group) => group.1.push(name),
            None => groups.push((form, vec![name])),
        }
    }
    groups.sort_by_key(|group| group.0);
    groups
}
