//! Where the proofs of one source text and their arms lie, as JSON.
//!
//! A stand-in until the language answers for a cursor itself: the proofs and
//! arms are the parser's own slots, and each is widened to the braces that
//! enclose it, as the language's tokenizer finds them.

use std::ops::Range;

use caffeine_front::parser::{LexemeKind, Slot, parse, tokenize};
use serde_json::{Value, json};

/// `{"status": "outline", "scopes": [{"spec", "path", "span"}]}`: one scope
/// for each proof and one for each of its arms, with half-open spans of
/// zero-based UTF-8 byte offsets. A text that does not parse has
/// `{"status": "unavailable", "error"}`.
pub fn outline_json(source: &str) -> String {
    let document = match parse(source) {
        Ok(document) => document,
        Err(error) => {
            return json!({ "status": "unavailable", "error": error.message }).to_string();
        }
    };
    let blocks = blocks(source);
    let mut scopes: Vec<Value> = Vec::new();
    let mut proofs: Vec<Range<usize>> = Vec::new();
    for slot in &document.slots {
        let around = |block: &&Block| block.inside.contains(&slot.body_start);
        let Some(proof) = blocks.iter().rfind(around) else {
            continue;
        };
        let span = line_start(source, proof.open)..proof.close;
        if !proofs.contains(&span) {
            proofs.push(span.clone());
            scopes.push(scope(slot, false, span));
        }
        let arm = blocks.iter().find(around).filter(|_| slot.case.is_some());
        scopes.extend(arm.map(|arm| scope(slot, true, arm.after..arm.close)));
    }
    json!({ "status": "outline", "scopes": scopes }).to_string()
}

fn scope(slot: &Slot, arm: bool, span: Range<usize>) -> Value {
    let path: Vec<&String> = slot.case.iter().filter(|_| arm).collect();
    json!({
        "spec": slot.theorem,
        "path": path,
        "span": { "start": span.start, "end": span.end },
    })
}

/// A pair of braces.
struct Block {
    /// Where the opening brace is.
    open: usize,
    /// Where the first token after the brace before this block is: for an
    /// arm, the start of its pattern.
    after: usize,
    /// From after the opening brace up to and including the closing one.
    inside: Range<usize>,
    /// The end of the closing brace.
    close: usize,
}

/// Every matched pair of braces, in the order they close: of the blocks
/// around one place the innermost comes first.
fn blocks(source: &str) -> Vec<Block> {
    let mut open: Vec<(usize, usize, usize)> = Vec::new();
    let mut blocks: Vec<Block> = Vec::new();
    // The first token since the last brace.
    let mut first = None;
    for lexeme in tokenize(source) {
        if lexeme.kind == LexemeKind::Comment {
            continue;
        }
        if lexeme.kind != LexemeKind::Symbol || !matches!(lexeme.text, "{" | "}") {
            first.get_or_insert(lexeme.start);
            continue;
        }
        if lexeme.text == "{" {
            open.push((lexeme.start, first.unwrap_or(lexeme.start), lexeme.end));
        } else if let Some((opened, after, inside)) = open.pop() {
            blocks.push(Block {
                open: opened,
                after,
                inside: inside..lexeme.end,
                close: lexeme.end,
            });
        }
        first = None;
    }
    blocks
}

fn line_start(source: &str, at: usize) -> usize {
    source[..at].rfind('\n').map_or(0, |newline| newline + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SWAP: &str = include_str!("../../../examples/swap.caf");
    const TWICE: &str = include_str!("../../../examples/twice.caf");

    fn scopes(source: &str) -> Vec<(String, Vec<String>, String)> {
        let reply: Value = serde_json::from_str(&outline_json(source)).unwrap();
        let scopes = reply["scopes"].as_array().unwrap().iter();
        let text = |scope: &Value| {
            let at = |key: &str| scope["span"][key].as_u64().unwrap() as usize;
            source[at("start")..at("end")].to_owned()
        };
        let path = |scope: &Value| {
            let names = scope["path"].as_array().unwrap().iter();
            names
                .map(|name| name.as_str().unwrap().to_owned())
                .collect()
        };
        scopes
            .map(|scope| {
                (
                    scope["spec"].as_str().unwrap().to_owned(),
                    path(scope),
                    text(scope),
                )
            })
            .collect()
    }

    #[test]
    fn a_proof_and_its_arms_are_scopes() {
        let found = scopes(SWAP);
        let places: Vec<(&str, Vec<String>)> = found
            .iter()
            .map(|(spec, path, _)| (spec.as_str(), path.clone()))
            .collect();
        let expect = [
            ("countdown", vec![]),
            ("countdown", vec!["Z".to_owned()]),
            ("countdown", vec!["S".to_owned()]),
        ];
        assert_eq!(places, expect);
        assert!(found[0].2.starts_with("proof countdown {") && found[0].2.ends_with("}\n}"));
        assert!(found[1].2.starts_with("Z {") && found[1].2.ends_with("close\n        }"));
        assert!(found[2].2.starts_with("S(k) {") && found[2].2.contains("use turn(k, m)"));
    }

    #[test]
    fn a_proof_without_arms_is_one_scope() {
        let found = scopes(TWICE);
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].0.as_str(), found[0].1.len()), ("twice", 0));
        assert!(found[0].2.starts_with("proof twice {") && found[0].2.ends_with("close\n}"));
    }

    #[test]
    fn a_text_that_does_not_parse_has_no_outline() {
        let reply: Value = serde_json::from_str(&outline_json("proof {")).unwrap();
        assert_eq!(reply["status"], "unavailable");
        assert!(reply["scopes"].is_null());
    }
}
