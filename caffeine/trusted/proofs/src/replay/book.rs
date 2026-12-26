//! What a file declares and what is known of it so far.
use super::*;

#[derive(Default)]
pub struct Book<'a> {
    pub signature: Signature<'a>,
    pub specs: BTreeMap<&'a str, Spec<'a>>,
    pub definitions: BTreeMap<&'a str, Definition<'a>>,
    pub standing: Standing<'a>,
    // The specs that the present proof may cite.
    pub offered: BTreeSet<&'a str>,
    /// The specs with a proof that failed. What cites one waits for it.
    pub unfinished: BTreeSet<&'a str>,
    /// Whether the file is read twice.
    pub twice: bool,
}

/// A checked definition: what its lines say of the inputs, as one rule.
pub struct Definition<'a> {
    pub params: Vec<Parameter<'a>>,
    pub says: Formula<'a>,
    pub span: Span,
}

impl Book<'_> {
    /// Whether the file has data types or definitions, or a proof that cites
    /// something further down. The words that come with them mean nothing
    /// special in any other file.
    pub fn defines(&self) -> bool {
        self.twice
    }

    /// Why the finder and the record leave such a file alone.
    pub fn beyond(&self) -> &'static str {
        match self.signature.forms.is_empty() && self.definitions.is_empty() {
            false => "has data types or definitions",
            true => "has a proof that cites a statement further down, or one without a proof",
        }
    }

    /// Where the rule or definition of this name is written.
    pub fn place_of(&self, name: &str) -> &Span {
        match self.definitions.get(name) {
            Some(definition) => &definition.span,
            None => &self.specs[name].span,
        }
    }
}
