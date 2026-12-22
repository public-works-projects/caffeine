use serde_json::Value;

mod tree;
use tree::{Quantifier, items, roots, single, sort, term};

pub(super) fn describe(kind: &str, data: &Value) -> Option<String> {
    match kind {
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

#[cfg(test)]
mod tests;
