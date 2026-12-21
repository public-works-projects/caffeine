//! Parser for the emitted snapshot subset. It builds its own tree from text.
mod expression;
mod layout;
mod tokens;

use super::{Binder, Expr, Head, Id, declarations::Signature};
use std::str::Lines;
use tokens::Tokens;

pub(super) enum Clause {
    Plain(Expr),
    If(Expr, Vec<Expr>),
}

pub(super) enum Fact {
    Clause(Clause),
    Rule(Head, Clause),
    Group {
        negative: bool,
        guard: Expr,
        members: Vec<Expr>,
    },
}

pub(super) struct Read {
    pub(super) signature: Signature,
    pub(super) facts: Vec<Fact>,
}

pub(super) fn read(text: &str) -> Result<Read, String> {
    if text.len() > caffeine_evidence::LIMIT {
        return Err("snapshot text exceeds the observation limit".into());
    }
    let text = layout::join(text)?;
    let (start, _) = text
        .match_indices("theorem {")
        .find(|(i, _)| *i == 0 || text.as_bytes()[i - 1] == b'\n')
        .ok_or("expected an anonymous snapshot theorem")?;
    let (declarations, body) = text.split_at(start);
    Ok(Read {
        signature: Signature::read(declarations)?,
        facts: theorem(body)?,
    })
}

impl Clause {
    pub(super) fn expand(self) -> Expr {
        match self {
            Self::Plain(term) => term,
            Self::If(term, premises) => {
                let operands = std::iter::once(term)
                    .chain(premises.into_iter().map(|p| Expr::app("not", vec![p])))
                    .collect();
                Expr::app("or", operands)
            }
        }
    }
}

fn theorem(text: &str) -> Result<Vec<Fact>, String> {
    let mut lines = text.lines();
    if lines.next() != Some("theorem {") {
        return Err("expected an anonymous snapshot theorem".into());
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
        let fact = if line.starts_with("rule ") {
            rule(line, &mut lines)?
        } else if line.ends_with('{') {
            group(line, &mut lines)?
        } else {
            Fact::Clause(clause(line, &[])?)
        };
        facts.push(fact);
    }
    Err("missing snapshot goal".into())
}

fn clause(line: &str, scope: &[Binder]) -> Result<Clause, String> {
    let mut tokens = Tokens::read(line)?;
    let expression = tokens.expression(scope, 0)?;
    let result = if tokens.eat("if") {
        Clause::If(expression, tokens.comma_expressions(scope)?)
    } else {
        Clause::Plain(expression)
    };
    tokens.finish()?;
    Ok(result)
}

fn rule(line: &str, lines: &mut Lines<'_>) -> Result<Fact, String> {
    let mut tokens = Tokens::read(line)?;
    tokens.need("rule")?;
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
    let body = clause(lines.next().ok_or("missing rule body")?, &scope)?;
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
                return Ok(Fact::Rule(head, body));
            }
            _ => return Err("expected a trigger, no_pattern or rule close".into()),
        }
        atoms.finish()?;
    }
    Err("unclosed snapshot rule".into())
}

fn group(line: &str, lines: &mut Lines<'_>) -> Result<Fact, String> {
    let mut tokens = Tokens::read(line)?;
    let negative = match tokens.next()? {
        "if" => true,
        "unless" => false,
        _ => return Err("invalid snapshot group".into()),
    };
    let guard = tokens.expression(&[], 0)?;
    tokens.need("{")?;
    tokens.finish()?;
    let mut members = Vec::new();
    for line in lines {
        if line.trim() == "}" {
            if members.len() < 2 {
                return Err("snapshot group needs at least two members".into());
            }
            return Ok(Fact::Group {
                negative,
                guard,
                members,
            });
        }
        let mut tokens = Tokens::read(line)?;
        members.push(tokens.expression(&[], 0)?);
        tokens.finish()?;
    }
    Err("unclosed snapshot group".into())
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
