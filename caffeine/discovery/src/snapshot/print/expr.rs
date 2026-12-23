use super::super::{Binder, Expr, Head, Id, Quant, division, mixed, real, word};

const QUANTIFIER: u8 = 1;
const IMPLICATION: u8 = 2;
const OR: u8 = 3;
const AND: u8 = 4;
const NOT: u8 = 5;
const COMPARISON: u8 = 6;
const ADD: u8 = 7;
const MUL: u8 = 8;
const ATOM: u8 = 9;

pub(super) fn text(term: &Expr, scope: &[Binder]) -> Result<String, String> {
    expression(term, scope, 0)
}

pub(super) fn sequence(terms: &[Expr], scope: &[Binder]) -> Result<String, String> {
    Ok(terms
        .iter()
        .map(|arg| text(arg, scope))
        .collect::<Result<Vec<_>, _>>()?
        .join(", "))
}

fn expression(term: &Expr, scope: &[Binder], minimum: u8) -> Result<String, String> {
    let (value, power) = match term {
        Expr::Bound(index) => {
            let binder = scope
                .iter()
                .rev()
                .nth(*index)
                .ok_or("unbound snapshot variable")?;
            (binder.name.clone(), ATOM)
        }
        Expr::Quant(quant) => (quantifier(quant, scope)?, QUANTIFIER),
        Expr::App(name, args) => application(name, args, scope)?,
    };
    if power < minimum {
        Ok(format!("({value})"))
    } else {
        Ok(value)
    }
}

fn application(name: &str, args: &[Expr], scope: &[Binder]) -> Result<(String, u8), String> {
    if let (real::QUOTIENT, [a, b]) = (name, args) {
        return Ok((
            format!(
                "{}({}, {})",
                real::SURFACE_QUOTIENT,
                text(a, scope)?,
                text(b, scope)?
            ),
            ATOM,
        ));
    }
    if args.is_empty()
        && let Some((numeral, _)) = real::surface(name)
    {
        return Ok((numeral, ATOM));
    }
    if args.is_empty()
        && let Some(literal) = word::literal_head(name)
    {
        return Ok((literal.source(), ATOM));
    }
    let infix = match name {
        "=>" => Some(("implies", IMPLICATION)),
        "or" => Some(("or", OR)),
        "and" => Some(("and", AND)),
        "=" | "<" | "<=" | ">" | ">=" => Some((name, COMPARISON)),
        "+" => Some(("+", ADD)),
        "*" => Some(("*", MUL)),
        _ => None,
    };
    if let Some((operator, power)) = infix {
        return infix_text(operator, args, scope, power);
    }
    if let ("not", [argument]) = (name, args) {
        if let Some(eq) = argument.operands("=") {
            return infix_text("!=", eq, scope, COMPARISON);
        }
        return Ok((format!("not {}", expression(argument, scope, NOT)?), NOT));
    }
    if let ("ite", [guard, yes, no]) = (name, args) {
        return Ok((
            format!(
                "if {} then {} else {}",
                text(guard, scope)?,
                text(yes, scope)?,
                text(no, scope)?
            ),
            QUANTIFIER,
        ));
    }
    if scope.iter().any(|binder| binder.name == name) {
        return Err(format!(
            "snapshot application '{name}' would be captured by a binder"
        ));
    }
    if let Some(name) = division::surface(name)
        .or_else(|| mixed::by_internal(name).map(|rank| rank.surface))
        .or_else(|| word::by_internal(name).map(|rank| rank.surface))
    {
        Ok((format!("{name}({})", sequence(args, scope)?), ATOM))
    } else if args.is_empty() {
        Ok((name.into(), ATOM))
    } else {
        Ok((format!("{name}({})", sequence(args, scope)?), ATOM))
    }
}

fn infix_text(
    operator: &str,
    args: &[Expr],
    scope: &[Binder],
    power: u8,
) -> Result<(String, u8), String> {
    let values = args
        .iter()
        .map(|arg| expression(arg, scope, power + 1))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((values.join(&format!(" {operator} ")), power))
}

pub(super) fn binders(values: &[Binder]) -> String {
    values
        .iter()
        .map(|value| format!("{}: {}", value.name, value.sort))
        .collect::<Vec<_>>()
        .join(", ")
}

fn id(value: &Id) -> String {
    match value {
        Id::Name(name) if super::super::name(name) => name.clone(),
        Id::Name(name) => serde_json::to_string(name).unwrap(),
        Id::Number(number) => format!("#{number}"),
    }
}

pub(super) fn scalar_metadata(head: &Head, show_qid: bool) -> String {
    let mut attributes = String::new();
    if show_qid && let Some(value) = &head.qid {
        attributes.push_str(&format!(" @qid({})", id(value)));
    }
    if let Some(value) = &head.skid {
        attributes.push_str(&format!(" @skid({})", id(value)));
    }
    if head.weight != 1 {
        attributes.push_str(&format!(" @weight({})", head.weight));
    }
    attributes
}

fn quantifier(quant: &Quant, scope: &[Binder]) -> Result<String, String> {
    let head = &quant.head;
    let mut inner = scope.to_vec();
    inner.extend(head.binders.iter().cloned());
    let mut attributes = scalar_metadata(head, true);
    for group in &head.patterns {
        attributes.push_str(&format!(" @trigger({})", sequence(group, &inner)?));
    }
    for term in &head.no_patterns {
        attributes.push_str(&format!(" @no_pattern({})", text(term, &inner)?));
    }
    let keyword = if head.universal { "forall" } else { "exists" };
    Ok(format!(
        "{keyword} {}{attributes}. {}",
        binders(&head.binders),
        text(&quant.body, &inner)?
    ))
}
