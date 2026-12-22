//! Place proposed measures using the parsed byte ranges of the proof headers.
use crate::parser::{self, Document};
use caffeine_kernel::{CheckFailure, check_detailed};
use serde_json::{Value, json};
use std::{collections::BTreeMap, ops::Range};

struct Edit {
    range: Range<usize>,
    replacement: String,
}

pub(super) struct Proposals<'a> {
    source: &'a str,
    newline: &'static str,
    pub(super) all_checked: bool,
    edits: Vec<Edit>,
}

impl<'a> Proposals<'a> {
    pub(super) fn new(doc: &Document, source: &'a str) -> Self {
        let newline = if source.contains("\r\n") {
            "\r\n"
        } else if source.contains('\r') && !source.contains('\n') {
            "\r"
        } else {
            "\n"
        };
        Self {
            source,
            newline,
            all_checked: check_detailed(&doc.decls, None).is_ok(),
            edits: Vec::new(),
        }
    }

    pub(super) fn group(
        &mut self,
        doc: &Document,
        lines: &BTreeMap<&str, String>,
    ) -> Option<String> {
        let mut edits = Vec::new();
        for (&name, line) in lines {
            let range = doc.measure_slots.get(name)?.clone();
            let old = self.source.get(range.clone())?;
            if old != line {
                let replacement = if range.is_empty() {
                    insertion(self.source, range.start, self.newline, line)
                } else {
                    replace_measure(self.source, range.start, old, self.newline, line)
                };
                edits.push(Edit { range, replacement });
            }
        }
        let updated = apply(self.source, &mut edits)?;
        self.edits.extend(edits);
        Some(updated)
    }

    pub(super) fn finish(mut self, value: &mut Value) {
        let edited = apply(self.source, &mut self.edits);
        let status = edited.as_deref().map(edited_status);
        value["edited"] = json!(edited);
        value["edited_status"] = json!(status);
        value["edited_checked"] = json!(status.map(|status| status == "checked"));
    }
}

// A continued measure can contain line comments. Keep them in order above
// the new measure. The trailing comment is outside the parser-owned span.
fn replace_measure(source: &str, at: usize, old: &str, newline: &str, line: &str) -> String {
    let prefix = source[..at].rsplit(['\r', '\n']).next().unwrap_or("");
    let indent = &prefix[..prefix.len() - prefix.trim_start().len()];
    let mut text = String::new();
    for comment in parser::tokenize(old)
        .into_iter()
        .filter(|t| t.kind == parser::LexemeKind::Comment)
    {
        text.push_str(comment.text);
        text.push_str(newline);
        text.push_str(indent);
    }
    text.push_str(line);
    text
}

fn insertion(source: &str, at: usize, newline: &str, line: &str) -> String {
    let prefix = source[..at].rsplit(['\r', '\n']).next().unwrap_or("");
    let indent = prefix.len() - prefix.trim_start_matches(char::is_whitespace).len();
    let leading = &prefix[..indent];
    if indent == prefix.len() {
        format!("{line}{newline}{leading}")
    } else {
        // Once the inline body moves, restore its lexical indentation so
        // continued proof lines retain the same relative indentation.
        format!("{newline}{leading}    {line}{newline}{leading}")
    }
}

fn apply(source: &str, edits: &mut [Edit]) -> Option<String> {
    if edits.is_empty() {
        return None;
    }
    edits.sort_unstable_by_key(|edit| edit.range.start);
    let mut result = String::with_capacity(source.len());
    let mut end = 0;
    for edit in edits {
        result.push_str(source.get(end..edit.range.start)?);
        result.push_str(&edit.replacement);
        end = edit.range.end;
    }
    result.push_str(source.get(end..)?);
    Some(result)
}

fn edited_status(source: &str) -> &'static str {
    let Ok(doc) = parser::parse(source) else {
        return "input-error";
    };
    match check_detailed(&doc.decls, None) {
        Ok(_) => "checked",
        Err(CheckFailure::Open(_)) => "open",
        Err(CheckFailure::Rejected(_)) => "input-error",
    }
}
