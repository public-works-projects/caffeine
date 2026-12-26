//! What a file declares and what is known of it so far.
use super::*;

#[derive(Default)]
pub struct Book<'a> {
    pub signature: Signature<'a>,
    pub specs: BTreeMap<&'a str, Spec<'a>>,
    /// The `def spec`s with the name of their function.
    pub definitions: BTreeMap<&'a str, Definition<'a>>,
    /// What all of them say about each function together.
    pub meanings: BTreeMap<&'a str, Meaning<'a>>,
    /// Their names, each with the proofs that its functions rest on.
    pub by_definition: BTreeMap<&'a str, BTreeSet<&'a str>>,
    pub standing: Standing<'a>,
    // The specs that the present proof may cite.
    pub offered: BTreeSet<&'a str>,
    /// The specs with a proof that failed. What cites one waits for it.
    pub unfinished: BTreeSet<&'a str>,
    /// Whether the file is read twice.
    pub twice: bool,
}

/// The specs that say what a function is, those of them whose conditions never
/// hold, and where nothing is said.
pub struct Meaning<'a> {
    pub by: Vec<&'a str>,
    pub idle: Vec<&'a str>,
    pub gaps: Vec<String>,
    /// A case where the search for gaps had to stop: something may be said
    /// there, and there may be more such cases.
    pub unsure: Vec<String>,
    /// What shows that its steps agree, where the checker does not see it.
    pub valid: BTreeSet<&'a str>,
    /// What shows that they leave nothing out.
    pub total: Option<&'a str>,
    /// That some step applies to every input, if the checker sees that by
    /// itself. It is cited as `total f(..)`, like what such a proof shows.
    pub covers: Option<Definition<'a>>,
    /// Such proofs of what the checker sees by itself.
    pub spare: Vec<&'a str>,
}

/// A checked definition, to be cited by the name of the function.
pub struct Definition<'a> {
    pub params: Vec<Parameter<'a>>,
    pub says: Formula<'a>,
    pub span: Span,
}

impl<'a> Book<'a> {
    /// The statements that this word behind `by` leads to: itself, or, for a
    /// definition with the name of its function, the proofs behind that.
    pub(crate) fn cites(&self, word: &'a str) -> Vec<&'a str> {
        if self.specs.contains_key(word) {
            return vec![word];
        }
        let proofs = self.by_definition.get(word);
        proofs.into_iter().flatten().copied().collect()
    }

    /// Whether the file has data types or definitions, or a proof that cites
    /// something further down. The words that come with them mean nothing
    /// special in any other file.
    pub fn defines(&self) -> bool {
        self.twice
    }

    /// Why the finder and the record leave such a file alone.
    pub fn beyond(&self) -> &'static str {
        if self.signature.numbers {
            return "has whole numbers";
        }
        match self.signature.forms.is_empty() && self.meanings.is_empty() {
            false => "has data types or definitions",
            true => "has a proof that cites a statement further down, or one without a proof",
        }
    }

    // The specs to cite for a function if none has its name.
    pub(super) fn said_in(&self, name: &str) -> Option<String> {
        let by = &self.meanings.get(name)?.by;
        let by: Vec<_> = by.iter().map(|by| format!("`{by}`")).collect();
        (!by.is_empty() && !self.definitions.contains_key(name))
            .then(|| format!("What it is stands in {}. Cite that", by.join(" and ")))
    }

    /// Where the rule or definition of this name is written.
    pub fn place_of(&self, name: &str) -> &Span {
        match self.definitions.get(name) {
            Some(definition) => &definition.span,
            None => &self.specs[name].span,
        }
    }
}
