//! Copyable discovery snapshots. The checker never consumes this representation.
mod aliases;
mod capture;
mod datatypes;
mod declarations;
mod division;
mod mixed;
mod parametric;
pub use parametric::display as display_parametric;
mod parse;
mod print;
mod real;
mod smt;
#[cfg(test)]
mod tests;
mod typed_smt;
mod verify;
mod word;
mod word_alias;
pub use typed_smt::replay as replay_parametric;
pub use word_alias::{word_solver_alias, word_surface_alias};

use serde_json::Value;

// The pinned fork reports Z3_OP_ITE as "if" in the AST. SMT-LIB
// spells it "ite". Only interpret this alias at the built-in kind.
fn interpreted_head(head: &str, kind: u64) -> Result<&str, String> {
    match (head, kind) {
        ("if" | "ite", 260) => Ok("ite"),
        ("if" | "ite", _) | (_, 260) => Err("invalid conditional symbol or kind".into()),
        _ => Ok(head),
    }
}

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
        let roots = capture::snapshot_header(roots, &mut signature)?;
        let facts = roots
            .iter()
            .map(|node| capture::fact(node, &mut signature))
            .collect::<Result<_, _>>()?;
        Ok(Self { signature, facts })
    }
}

/// Render one captured assertion vector in the Caffeine snapshot grammar.
pub fn render(json: &str) -> Result<String, String> {
    print::snapshot(&Snapshot::read(json)?)
}

/// Parse the emitted text and compare its typed structure with the captured
/// assertion vector in capture order.
pub fn verify(json: &str) -> Result<(), String> {
    let snapshot = Snapshot::read(json)?;
    let rendered = print::snapshot(&snapshot)?;
    verify::snapshot(&snapshot, &rendered)
}

/// Reopen a printed snapshot as declarations followed by assertions in SMT-LIB.
/// The anonymous spec and its `show false` line frame the assertions.
pub fn reopen(text: &str) -> Result<String, String> {
    smt::script(parse::read(text)?)
}

/// Whether exact SMT re-entry will encode some captured Real numeral as
/// a division application in the parser, before assertion simplification.
pub fn reopens_as_division(text: &str) -> bool {
    text.lines()
        .next()
        .is_some_and(|line| line == real::QUOTIENT_NOTE)
        && parse::read(text).is_ok()
}

/// Report reversible solver spellings that needed an alias in the surface text.
pub fn aliases(text: &str) -> Result<Vec<String>, String> {
    aliases::report(parse::read(text)?)
}

const ALIAS_PREFIX: &str = "__z3_symbol_";

/// Alias Ordering names and lookalike identifiers in an anonymous query view.
/// These aliases decode to the original native symbols when reopened.
pub fn ordering_query_alias(symbol: &str) -> Option<String> {
    (caffeine_kernel::syntax::ordering::reserved(symbol) || symbol.starts_with(ALIAS_PREFIX))
        .then(|| source_symbol(symbol))
}

fn source_symbol(symbol: &str) -> String {
    if name(symbol)
        && !matches!(symbol, "Bool" | "Int" | "Real" | "ite")
        && !symbol.starts_with(ALIAS_PREFIX)
        && !symbol.starts_with(datatypes::TESTER_PREFIX)
    {
        return symbol.into();
    }
    escaped_symbol(symbol)
}

fn term_symbol(symbol: &str) -> String {
    if let Some(surface) = division::surface_alias(symbol)
        .or_else(|| mixed::surface_alias(symbol))
        .or_else(|| word::surface_alias(symbol))
    {
        return surface.into();
    }
    if division::head(symbol).is_some() || mixed::native(symbol) || word::native(symbol) {
        return escaped_symbol(symbol);
    }
    source_symbol(symbol)
}

fn escaped_symbol(symbol: &str) -> String {
    use std::fmt::Write;
    let mut alias = ALIAS_PREFIX.to_owned();
    for byte in symbol.as_bytes() {
        write!(alias, "{byte:02x}").unwrap();
    }
    alias
}

fn original_symbol(surface: &str) -> Result<String, String> {
    decode_symbol(surface, source_symbol)
}

fn original_term_symbol(surface: &str) -> Result<String, String> {
    if let Some(raw) = division::solver_alias(surface).or_else(|| mixed::solver_alias(surface)) {
        return Ok(raw.into());
    }
    if let Some(raw) = word::solver_alias(surface) {
        return Ok(raw);
    }
    decode_symbol(surface, term_symbol)
}

fn decode_symbol(surface: &str, canonical: fn(&str) -> String) -> Result<String, String> {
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
    if !remainder.is_empty() || canonical(&decoded) != surface {
        return Err("noncanonical snapshot symbol alias".into());
    }
    Ok(decoded)
}

fn name(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c == '!' || c.is_alphanumeric())
        && !division::reserved(text)
        && mixed::by_source(text).is_none()
        && !caffeine_kernel::syntax::ordering::reserved(text)
        && text != real::SURFACE_QUOTIENT
        && !word::reserved(text)
        && !matches!(
            text,
            "and"
                | "or"
                | "not"
                | "implies"
                | "if"
                | "then"
                | "else"
                | "forall"
                | "exists"
                | "true"
                | "false"
                | "axiom"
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
                | "match"
                | "cases"
                | "decreases"
                | "arith"
                | "rank"
                | "defined"
                | "by"
                | "spec"
                | "proof"
                | "postulate"
                | "todo"
                | "allow"
        )
}
