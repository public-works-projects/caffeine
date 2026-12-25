use serde_json::Value;

mod tree;
use tree::{Quantifier, items, roots, single, sort, term};

pub(super) fn describe(kind: &str, data: &Value) -> Option<String> {
    match kind {
        "arithmetic" => arithmetic(data),
        "specialize" => specialization(data),
        "der" | "skolem" => substitution(kind, data),
        _ => instantiation(super::queue_label(kind)?, data),
    }
}

fn instantiation(label: &str, data: &Value) -> Option<String> {
    let quantifier = Quantifier::read(single(data.get("quantifier")?)?)?;
    let arguments = items(roots(data.get("arguments")?)?.iter().map(term))?;
    let description = quantifier.describe()?;
    Some(format!("{label} · {description} · arguments ({arguments})"))
}

fn substitution(kind: &str, data: &Value) -> Option<String> {
    let quantifier = Quantifier::read(single(data.get("quantifier")?)?)?;
    let index = usize::try_from(data.get("binder")?.as_u64()?).ok()?;
    let binder = quantifier.binder(index)?;
    let value = term(single(data.get("term")?)?)?;
    let action = if kind == "der" {
        "Equality elimination"
    } else {
        "Skolem witness"
    };
    Some(format!(
        "{action} · {} · {binder} ↦ {value}",
        quantifier.describe()?,
    ))
}

fn specialization(data: &Value) -> Option<String> {
    let entry = |entry: &Value| {
        let [parameter, actual] = entry.as_array()?.as_slice() else {
            return None;
        };
        Some(format!("{} ↦ {}", sort(parameter)?, sort(actual)?))
    };
    let replacement = items(data.get("substitution")?.as_array()?.iter().map(entry))?;
    let describe = |field| {
        let expressions = roots(data.get(field)?)?;
        if expressions.is_empty() {
            return None;
        }
        items(expressions.iter().map(tree::describe))
    };
    Some(format!(
        "Sort specialization · {replacement} · original {} · instance {}",
        describe("original")?,
        describe("instance")?,
    ))
}

fn arithmetic(data: &Value) -> Option<String> {
    let terms = roots(data.get("terms")?)?;
    let kind = data.get("kind")?.as_str()?;
    if kind == "rewrite" {
        let [before, after] = terms else { return None };
        return Some(format!(
            "Integer rewrite · {} → {}",
            tree::arithmetic_term(before)?,
            tree::arithmetic_term(after)?
        ));
    }
    let heading = match kind {
        "linear_conflict" => "Linear conflict".into(),
        "derived_bound" => format!(
            "Derived bound · conclusion {} · candidate weighted rows",
            arithmetic_atom(terms, data.get("conclusion")?)?
        ),
        "integer_cut" => format!(
            "Integer cut · conclusion {} · support",
            arithmetic_atom(terms, data.get("conclusion")?)?
        ),
        _ => return None,
    };
    let rows = data.get("rows")?.as_array()?;
    if rows.is_empty() {
        return None;
    }
    let row = |record: &Value| {
        let fact = row_text(terms, record)?;
        if kind == "integer_cut" {
            Some(fact)
        } else {
            Some(format!(
                "{} × ({fact})",
                record.get("coefficient")?.as_str()?
            ))
        }
    };
    Some(format!("{heading} · {}", items(rows.iter().map(row))?))
}

fn row_text(terms: &[Value], record: &Value) -> Option<String> {
    Some(if record.get("atom").is_some() {
        arithmetic_atom(terms, record)?
    } else {
        if record.get("negated").is_some() {
            return None;
        }
        format!(
            "{} = {}",
            arithmetic_operand(terms, record, "lhs")?,
            arithmetic_operand(terms, record, "rhs")?
        )
    })
}

#[cfg(test)]
// Studio can show individual facts without reverse-parsing the prose.
// Keep the raw term table and zero-based indices in solver order.
pub(super) fn display_fields(data: &mut Value) {
    let Some(kind) = data.get("kind").and_then(Value::as_str) else {
        return;
    };
    let Some(terms) = data.get("terms").and_then(roots) else {
        return;
    };
    if kind == "rewrite" {
        if let [before, after] = terms {
            let pair = [before, after].map(|term| exact(tree::arithmetic_term(term)));
            let [before, after] = pair;
            data["before_text"] = before;
            data["after_text"] = after;
        }
        return;
    }
    if !matches!(kind, "derived_bound" | "integer_cut" | "linear_conflict") {
        return;
    }
    let Some(rows) = data["rows"].as_array() else {
        return;
    };
    if rows.len() > 64 {
        return;
    }
    let facts = rows
        .iter()
        .map(|r| exact(row_text(terms, r)))
        .collect::<Vec<_>>();
    let conclusion = exact(arithmetic_atom(terms, &data["conclusion"]));
    if let Some(rows) = data["rows"].as_array_mut() {
        for (row, text) in rows.iter_mut().zip(facts) {
            if row.is_object() {
                row["text"] = text;
            }
        }
    }
    if data["conclusion"].is_object() {
        data["conclusion"]["text"] = conclusion;
    }
}

#[cfg(test)]
fn exact(text: Option<String>) -> Value {
    text.filter(|s| s.len() <= 4096 && !s.contains('…'))
        .map_or(Value::Null, Value::String)
}

fn arithmetic_atom(terms: &[Value], record: &Value) -> Option<String> {
    if record.get("lhs").is_some() || record.get("rhs").is_some() {
        return None;
    }
    let atom = arithmetic_operand(terms, record, "atom")?;
    Some(if record.get("negated")?.as_bool()? {
        format!("not {atom}")
    } else {
        atom
    })
}

fn arithmetic_operand(terms: &[Value], record: &Value, key: &str) -> Option<String> {
    let index = usize::try_from(record.get(key)?.as_u64()?).ok()?;
    tree::arithmetic_term(terms.get(index)?)
}

#[cfg(test)]
mod tests;
