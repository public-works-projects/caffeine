//! Copyable discovery snapshots. The checker never consumes this representation.
mod capture;
mod declarations;
mod parse;
mod print;
#[cfg(test)]
mod tests;
mod verify;

use serde_json::Value;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Expr {
    App(String, Vec<Expr>),
    Bound(usize),
    Quant(Box<Quant>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Quant {
    head: Head,
    body: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Head {
    universal: bool,
    binders: Vec<Binder>,
    qid: Option<Id>,
    skid: Option<Id>,
    weight: u64,
    patterns: Vec<Vec<Expr>>,
    no_patterns: Vec<Expr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Binder {
    name: String,
    sort: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Id {
    Name(String),
    Number(u64),
}

impl Expr {
    fn app(name: impl Into<String>, args: Vec<Self>) -> Self {
        Self::App(name.into(), args)
    }

    fn operands(&self, operator: &str) -> Option<&[Self]> {
        match self {
            Self::App(name, args) if name == operator => Some(args),
            _ => None,
        }
    }

    fn negative(&self) -> Option<&Self> {
        match self.operands("not")? {
            [arg] => Some(arg),
            _ => None,
        }
    }
}

struct Snapshot {
    declarations: String,
    names: std::collections::BTreeSet<String>,
    facts: Vec<Expr>,
}

impl Snapshot {
    fn read(json: &str, declarations: &str) -> Result<Self, String> {
        let raw: Value = serde_json::from_str(json).map_err(|error| error.to_string())?;
        let roots = raw
            .as_array()
            .ok_or("expected an array of snapshot facts")?;
        let mut signature = declarations::Signature::read(declarations)?;
        let facts = roots
            .iter()
            .map(|node| capture::fact(node, &mut signature))
            .collect::<Result<_, _>>()?;
        let names = signature.names();
        let declarations = signature.complete(declarations);
        Ok(Self {
            declarations,
            names,
            facts,
        })
    }
}

/// Render one captured assertion vector in the Caffeine snapshot grammar.
pub fn render(json: &str, declarations: &str, compact: bool) -> Result<String, String> {
    print::snapshot(&Snapshot::read(json, declarations)?, compact)
}

/// Parse the emitted text and compare its typed structure with the captured
/// assertion vector. Compact mode permits exactly the clause and group sugar.
pub fn verify(json: &str, declarations: &str, compact: bool) -> Result<(), String> {
    let snapshot = Snapshot::read(json, declarations)?;
    let rendered = print::snapshot(&snapshot, compact)?;
    verify::snapshot(&snapshot, &rendered, compact)
}

fn name(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c == '!' || c.is_alphanumeric())
        && !matches!(
            text,
            "and"
                | "or"
                | "not"
                | "implies"
                | "if"
                | "then"
                | "else"
                | "unless"
                | "forall"
                | "exists"
                | "true"
                | "false"
                | "theorem"
                | "show"
                | "rule"
                | "trigger"
                | "no_pattern"
                | "sort"
                | "constant"
                | "function"
                | "predicate"
                | "data"
                | "def"
                | "use"
                | "with"
                | "close"
                | "induction"
        )
}
