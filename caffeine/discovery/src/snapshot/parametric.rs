//! Typed presentation of captured parametric assertions.
mod catalog;
mod sorts;
mod terms;

#[cfg(test)]
mod tests;

use caffeine_evidence::LIMIT;
use serde_json::Value;
use std::fmt::Write;

use catalog::Catalog;
use sorts::Sorts;
use terms::Reader;

const DEPTH_LIMIT: usize = 128;

/// Render a parameterized capture using the ranks recorded by the worker.
/// A valid monomorphic capture is left to the ordinary snapshot renderer.
pub fn display(raw: &str) -> Result<Option<String>, String> {
    if raw.len() > LIMIT {
        return Err("raw snapshot exceeds the observation limit".into());
    }
    let value: Value = serde_json::from_str(raw).map_err(|error| error.to_string())?;
    let roots = array(&value)?;
    if !parameterized(&value) {
        super::Snapshot::read(raw)?;
        return Ok(None);
    }

    let (header, assertions) = roots
        .split_last()
        .filter(|(last, _)| last.is_object())
        .map_or((None, roots), |(last, rest)| (Some(last), rest));
    let mut sorts = Sorts::default();
    let catalog = Catalog::read(header, &mut sorts)?;
    let mut reader = Reader::new(sorts, catalog);
    let mut body = String::new();
    for assertion in assertions {
        let line = reader.assertion(assertion)?;
        append(&mut body, &format!("    {line}\n"))?;
    }
    let mut output = reader.preamble()?;
    append(&mut output, "\nspec {\n")?;
    append(&mut output, &body)?;
    append(&mut output, "\n    show false\n}\n")?;
    Ok(Some(output))
}

fn parameterized(value: &Value) -> bool {
    match value {
        Value::Array(values) => values.iter().any(parameterized),
        Value::Object(fields) => {
            fields.contains_key("var")
                || fields.contains_key("sort")
                || fields.get("args").is_some_and(nonempty_or_invalid)
                || fields.get("schemes").is_some_and(nonempty_or_invalid)
                || fields
                    .get("datatypes")
                    .and_then(Value::as_array)
                    .is_some_and(|types| types.iter().any(has_parameters))
                || fields.values().any(parameterized)
        }
        _ => false,
    }
}

fn has_parameters(value: &Value) -> bool {
    value
        .as_array()
        .and_then(|entry| entry.get(2))
        .is_some_and(nonempty_or_invalid)
}

fn nonempty_or_invalid(value: &Value) -> bool {
    value.as_array().is_none_or(|items| !items.is_empty())
}

fn array(value: &Value) -> Result<&[Value], String> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "expected a snapshot array".into())
}

fn name(value: &Value) -> Result<&str, String> {
    value
        .as_str()
        .filter(|name| !name.is_empty())
        .ok_or_else(|| "expected a snapshot name".into())
}

fn symbol(name: &str) -> String {
    if super::name(name) {
        return name.into();
    }
    serde_json::to_string(name).expect("serializing a string")
}

fn term_symbol(name: &str) -> String {
    if let Some(surface) = super::division::surface_alias(name)
        .or_else(|| super::mixed::surface_alias(name))
        .or_else(|| super::word::surface_alias(name))
    {
        return surface.into();
    }
    if super::division::head(name).is_some()
        || super::mixed::native(name)
        || super::word::native(name)
    {
        return serde_json::to_string(name).expect("serializing a string");
    }
    symbol(name)
}

fn append(output: &mut String, text: &str) -> Result<(), String> {
    if output.len() + text.len() > LIMIT {
        return Err("parametric snapshot display exceeds the observation limit".into());
    }
    output.write_str(text).unwrap();
    Ok(())
}
