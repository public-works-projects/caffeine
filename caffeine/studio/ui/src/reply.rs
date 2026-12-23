//! The checker's reply, as the worker serialises it. No language logic here.

use std::collections::HashMap;

use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
pub struct Reply {
    pub checked: bool,
    #[serde(default)]
    pub status: String,
    #[serde(default)]
    pub summary: String,
    /// The checked specs. The language has sent this list as `theorems`
    /// and is to send it as `specs`; either is read, one at a time.
    #[serde(default, alias = "theorems")]
    pub specs: Vec<Spec>,
    pub error: Option<Diagnostic>,
    /// Remarks that do not stop the text from being checked.
    #[serde(default)]
    pub warnings: Vec<String>,
    /// Every statement the text assumes without proof.
    #[serde(default)]
    pub postulates: Vec<String>,
    /// Every statement whose proof the text leaves unfinished.
    #[serde(default)]
    pub todo: Vec<String>,
    /// How the text wrote each postulate, by the bare name of its spec:
    /// `inline` or `separate`. A reply may have no such map, and a map
    /// may lack a name or say something else of it.
    pub postulate_forms: Option<HashMap<String, String>>,
}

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

impl Reply {
    /// The names by the form each was written in, in the order above, each
    /// group in the order given; no group is empty. Only the names given
    /// are grouped: the map says how each was written, not what is assumed.
    pub fn by_form<'a>(&self, names: &'a [String]) -> Vec<(Form, Vec<&'a str>)> {
        by_form(self.postulate_forms.as_ref(), names)
    }
}

/// The same for the map of any reply: each checker sends its own.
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

#[derive(Clone, Debug, Deserialize)]
pub struct Spec {
    pub name: String,
    pub statement: String,
    /// What this spec's proof rests on, through everything it uses.
    #[serde(default)]
    pub postulates: Vec<String>,
    #[serde(default)]
    pub todo: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Diagnostic {
    pub line: usize,
    pub column: usize,
    pub message: String,
    /// Set for an open goal only.
    pub theorem: Option<String>,
    pub case: Option<String>,
    pub assignment: Option<Assignment>,
    /// The arms left open besides this one, in the order of the text.
    #[serde(default)]
    pub other_arms: Vec<Arm>,
}

/// One further open arm of the proof the diagnostic is about.
#[derive(Clone, Debug, Deserialize)]
pub struct Arm {
    pub case: Option<String>,
    pub line: usize,
    pub column: usize,
    pub message: String,
    pub assignment: Option<Assignment>,
}

/// Ground constraints the kernel retained when it left a goal open. It is
/// not a counterexample to the source.
#[derive(Clone, Debug, Deserialize)]
pub struct Assignment {
    #[serde(default)]
    pub values: Vec<GroundValue>,
    #[serde(default)]
    pub partial_datatypes: bool,
    #[serde(default)]
    pub truncated: bool,
}

#[derive(Clone, Debug, Deserialize)]
pub struct GroundValue {
    pub term: String,
    pub value: bool,
}

impl Reply {
    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }

    /// An open goal: the text is well formed and a case is not proved.
    pub fn is_open(&self) -> bool {
        self.status == "open"
    }

    /// The headline for the answer pane.
    pub fn headline(&self) -> &'static str {
        match self.checked {
            true => "Checked",
            false => headline(&self.status),
        }
    }
}

/// The headline for a text that is not checked, by its status.
pub fn headline(status: &str) -> &'static str {
    match status {
        "open" => "Open",
        _ => "Input error",
    }
}
