//! Copyable discovery snapshots. The checker never consumes this representation.
mod aliases;
mod capture;
mod declarations;
mod parse;
mod print;
mod smt;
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
    signature: declarations::Signature,
    facts: Vec<Expr>,
}

impl Snapshot {
    fn read(json: &str) -> Result<Self, String> {
        if json.len() > caffeine_evidence::LIMIT {
            return Err("raw snapshot exceeds the observation limit".into());
        }
        let raw: Value = serde_json::from_str(json).map_err(|error| error.to_string())?;
        let roots = raw
            .as_array()
            .ok_or("expected an array of snapshot facts")?;
        let mut signature = declarations::Signature::default();
        let facts = roots
            .iter()
            .map(|node| capture::fact(node, &mut signature))
            .collect::<Result<_, _>>()?;
        Ok(Self { signature, facts })
    }
}

/// Render one captured assertion vector in the Caffeine snapshot grammar.
pub fn render(json: &str, compact: bool) -> Result<String, String> {
    print::snapshot(&Snapshot::read(json)?, compact)
}

/// Parse the emitted text and compare its typed structure with the captured
/// assertion vector. Compact mode permits exactly the clause and group sugar.
pub fn verify(json: &str, compact: bool) -> Result<(), String> {
    let snapshot = Snapshot::read(json)?;
    let rendered = print::snapshot(&snapshot, compact)?;
    verify::snapshot(&snapshot, &rendered, compact)
}

/// Reopen a printed snapshot as declarations followed by assertions in SMT-LIB.
/// The anonymous theorem and its `show false` line are source framing.
pub fn reopen(text: &str) -> Result<String, String> {
    smt::script(parse::read(text)?)
}

/// Report reversible solver spellings that needed an alias in the surface text.
pub fn aliases(text: &str) -> Result<Vec<String>, String> {
    aliases::report(parse::read(text)?)
}

const ALIAS_PREFIX: &str = "__z3_symbol_";

fn source_symbol(symbol: &str) -> String {
    if name(symbol)
        && !matches!(symbol, "Bool" | "Int" | "ite")
        && !symbol.starts_with(ALIAS_PREFIX)
    {
        return symbol.into();
    }
    use std::fmt::Write;
    let mut alias = ALIAS_PREFIX.to_owned();
    for byte in symbol.as_bytes() {
        write!(alias, "{byte:02x}").unwrap();
    }
    alias
}

fn original_symbol(surface: &str) -> Result<String, String> {
    let Some(hex) = surface.strip_prefix(ALIAS_PREFIX) else {
        return Ok(surface.into());
    };
    let (pairs, remainder) = hex.as_bytes().as_chunks::<2>();
    let decoded = pairs
        .iter()
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap_or("?"), 16))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "invalid snapshot symbol alias")?;
    let decoded = String::from_utf8(decoded).map_err(|_| "invalid snapshot symbol alias")?;
    if !remainder.is_empty() || source_symbol(&decoded) != surface {
        return Err("noncanonical snapshot symbol alias".into());
    }
    Ok(decoded)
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
