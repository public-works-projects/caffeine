//! The language's termination reply, with the one thing it leaves to the
//! host: where a proposed `decreases` line goes. The reply names lines, not
//! places, so the text with the lines inserted is worked out here, from the
//! language's own tokens, and checked before it is offered.

use caffeine_front::{
    parser::{Lexeme, LexemeKind, tokenize},
    service::{check_source, termination_source},
};
use serde_json::{Value, json};

/// `termination_source`'s JSON with two fields added: `edited`, the source
/// with every proposed line inserted, or null when there is nothing to
/// insert; and `edited_status`, the checker's `status` for that text.
pub fn termination_json(source: &str) -> String {
    let mut reply: Value = match serde_json::from_str(&termination_source(source)) {
        Ok(reply) => reply,
        Err(error) => json!({ "error": { "line": 0, "column": 0, "message": error.to_string() } }),
    };
    let edited = edited(source, &reply);
    let status = edited.as_deref().map(|edited| {
        let answer: Value = serde_json::from_str(&check_source(edited)).unwrap_or_default();
        answer["status"]
            .as_str()
            .unwrap_or("input-error")
            .to_owned()
    });
    reply["edited"] = json!(edited);
    reply["edited_status"] = json!(status);
    reply.to_string()
}

/// The source with each proposed line as the first line of its proof.
fn edited(source: &str, reply: &Value) -> Option<String> {
    let lexemes = tokenize(source);
    let mut inserts: Vec<(usize, String)> = Vec::new();
    for group in reply["groups"].as_array()? {
        let Some(proposal) = group["proposal"].as_object() else {
            continue;
        };
        for (member, line) in proposal {
            let (at, indent) = opening(source, &lexemes, member)?;
            inserts.push((at, format!("{indent}    {}\n", line.as_str()?)));
        }
    }
    if inserts.is_empty() {
        return None;
    }
    inserts.sort();
    let mut text = source.to_owned();
    for (at, line) in inserts.into_iter().rev() {
        text.insert_str(at, &line);
    }
    Some(text)
}

/// Where the line after `proof NAME {` begins, and the proof's own indent.
/// None when the proof is not found, does not break the line there, or
/// states a measure already.
fn opening<'a>(source: &'a str, lexemes: &[Lexeme], name: &str) -> Option<(usize, &'a str)> {
    let word = |lexeme: &Lexeme, text: &str| lexeme.kind == LexemeKind::Name && lexeme.text == text;
    let at = lexemes
        .windows(3)
        .position(|w| word(&w[0], "proof") && word(&w[1], name) && w[2].text == "{")?;
    let (proof, brace, next) = (&lexemes[at], &lexemes[at + 2], lexemes.get(at + 3)?);
    if next.line == brace.line || word(next, "decreases") {
        return None;
    }
    let line_start = |offset: usize| source[..offset].rfind('\n').map_or(0, |at| at + 1);
    let indent = &source[line_start(proof.start)..proof.start];
    indent
        .chars()
        .all(char::is_whitespace)
        .then_some((line_start(next.start), indent))
}

#[cfg(test)]
mod tests {
    use super::*;

    const MUTUAL: &str = include_str!("../../../examples/mutual.caf");

    #[test]
    fn proposed_measures_go_back_where_they_were() {
        let bare = MUTUAL
            .replace("    decreases t\n", "")
            .replace("    decreases f\n", "");
        assert_ne!(bare, MUTUAL);
        let reply: Value = serde_json::from_str(&termination_json(&bare)).unwrap();
        assert_eq!(reply["edited"], MUTUAL);
        assert_eq!(reply["edited_status"], "checked");
    }

    #[test]
    fn a_stated_measure_is_left_alone() {
        let reply: Value = serde_json::from_str(&termination_json(MUTUAL)).unwrap();
        assert_eq!(reply["edited"], Value::Null, "{reply}");
        assert_eq!(reply["edited_status"], Value::Null);
    }
}
