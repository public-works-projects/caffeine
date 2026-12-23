//! Standalone SMT replay of captured typed declarations and assertions.
mod catalog;
mod datatypes;
mod sorts;
mod terms;
#[cfg(test)]
mod tests;
mod word;

use super::{smt, source_symbol};
use caffeine_evidence::LIMIT;
use serde_json::Value;

const DEPTH: usize = 64;

/// Reconstruct the query. The caller decides whether to run it.
pub fn replay(raw: &str) -> Result<String, String> {
    if raw.len() > LIMIT {
        return Err("typed snapshot exceeds observation limit".into());
    }
    let raw: Value = serde_json::from_str(raw).map_err(|e| e.to_string())?;
    let roots = array(&raw)?;
    let (metadata, assertions) = match roots.split_last() {
        Some((last, terms)) if last.is_object() => (Some(last), terms),
        _ => (None, roots),
    };
    let mut catalog = catalog::Catalog::read(metadata)?;
    let mut script = String::new();
    for assertion in assertions {
        let fact = terms::fact(assertion, &mut catalog)?;
        smt::line(&mut script, format!("(assert {fact})"))?;
    }
    let mut output = catalog.declarations()?;
    if output.len() + script.len() > LIMIT {
        return Err("typed SMT replay exceeds observation limit".into());
    }
    output.push_str(&script);
    Ok(output)
}

fn array(value: &Value) -> Result<&[Value], String> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "expected a typed snapshot array".into())
}

fn name(value: &Value) -> Result<&str, String> {
    value
        .as_str()
        .ok_or_else(|| "expected a textual snapshot symbol".into())
}

fn symbol(raw: &str) -> Result<String, String> {
    if raw.len() > LIMIT / 4 {
        return Err("snapshot symbol exceeds observation limit".into());
    }
    smt::source_name(&source_symbol(raw))
}
