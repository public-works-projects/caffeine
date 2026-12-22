//! Parser for the emitted snapshot subset. It builds its own tree from text.
mod expression;
mod layout;
mod tokens;

use super::{Binder, Expr, Head, Id, Quant, declarations::Signature};
use std::str::Lines;
use tokens::Tokens;

pub(super) struct Read {
    pub(super) signature: Signature,
    pub(super) facts: Vec<Expr>,
}

pub(super) fn read(text: &str) -> Result<Read, String> {
    if text.len() > caffeine_evidence::LIMIT {
        return Err("snapshot text exceeds the observation limit".into());
    }
    let text = layout::join(text)?;
    let (start, _) = text
        .match_indices("spec {")
        .find(|(i, _)| *i == 0 || text.as_bytes()[i - 1] == b'\n')
        .ok_or("expected an anonymous snapshot spec")?;
    let (declarations, body) = text.split_at(start);
    Ok(Read {
        signature: Signature::read(declarations)?,
        facts: anonymous_spec(body)?,
    })
}

fn anonymous_spec(text: &str) -> Result<Vec<Expr>, String> {
    let mut lines = text.lines();
    if lines.next() != Some("spec {") {
        return Err("expected an anonymous snapshot spec".into());
    }
    let mut facts = Vec::new();
    while let Some(line) = lines.next() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if line == "show false" {
            if lines.next() == Some("}") && lines.next().is_none() {
                return Ok(facts);
            }
            return Err("unexpected text after snapshot goal".into());
        }
        let fact = if line.split_whitespace().next() == Some("spec") {
            named_spec(line, &mut lines)?
        } else {
            formula(line, &[])?
        };
        facts.push(fact);
    }
    Err("missing snapshot goal".into())
}

fn formula(line: &str, scope: &[Binder]) -> Result<Expr, String> {
    let mut tokens = Tokens::read(line)?;
    let expression = tokens.expression(scope, 0)?;
    tokens.finish()?;
    Ok(expression)
}

fn named_spec(line: &str, lines: &mut Lines<'_>) -> Result<Expr, String> {
    let mut tokens = Tokens::read(line)?;
    tokens.need("spec")?;
    let label = tokens.name()?.to_owned();
    tokens.need("(")?;
    let binders = tokens.binders()?;
    tokens.need(")")?;
    let mut head = new_head(true, binders);
    head.qid = Some(Id::Name(label));
    let scope = head.binders.clone();
    tokens.metadata(&scope, &mut head)?;
    tokens.need("{")?;
    tokens.finish()?;
    let body = formula(lines.next().ok_or("missing spec body")?, &scope)?;
    for line in lines {
        let mut atoms = Tokens::read(line)?;
        match atoms.next()? {
            "trigger" => {
                let group = if atoms.empty_parentheses() {
                    Vec::new()
                } else {
                    atoms.comma_expressions(&scope)?
                };
                head.patterns.push(group);
            }
            "no_pattern" => head.no_patterns.push(atoms.expression(&scope, 0)?),
            "}" => {
                atoms.finish()?;
                return Ok(Expr::Quant(Box::new(Quant { head, body })));
            }
            _ => return Err("expected a trigger, no_pattern or spec close".into()),
        }
        atoms.finish()?;
    }
    Err("unclosed snapshot spec".into())
}

fn new_head(universal: bool, binders: Vec<Binder>) -> Head {
    Head {
        universal,
        binders,
        qid: None,
        skid: None,
        weight: 1,
        patterns: Vec::new(),
        no_patterns: Vec::new(),
    }
}
