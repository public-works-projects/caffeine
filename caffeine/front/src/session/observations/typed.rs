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
        let fact = if record.get("atom").is_some() {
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
        };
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
