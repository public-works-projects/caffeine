//! Best-effort highlighting for an unfinished document. The scanner and
//! keyword set are shared with the reader. These hints never enter replay.
use caffeine_language::{Span, lex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Names<'a> {
    globals: BTreeMap<&'a str, &'static str>,
    parameters: BTreeMap<&'a str, BTreeSet<&'a str>>,
    scope: Option<&'a str>,
    header: bool,
    depth: usize,
    // Whether data types are declared, and whether this is inside one.
    data: bool,
    defines: bool,
    forms: bool,
    list: bool,
    parts: BTreeSet<&'a str>,
    // The first word of a proof in such a file, and what `decreases` lists.
    first: bool,
    measure: bool,
}

impl<'a> Names<'a> {
    fn kind(&mut self, prev: &str, text: &'a str, next: &str) -> Option<&'static str> {
        self.first = prev == "{" && self.depth == 1 && (self.data || self.defines) && !self.forms;
        match text {
            "}" => {
                self.depth = self.depth.saturating_sub(1);
                if self.depth == 0 {
                    self.scope = None;
                    self.forms = false;
                }
                self.header = false;
                return None;
            }
            "cases" if next == "{" && self.depth > 0 => return Some("keyword"),
            "unrestrict"
                if self.depth > 0 && lex::lift_keyword(next, self.globals.contains_key(text)) =>
            {
                return Some("keyword");
            }
            "{" => {
                self.measure = false;
                self.depth += 1;
                self.header = false;
                return None;
            }
            "(" | ")" if self.forms => {
                self.list = text == "(";
                return None;
            }
            "(" | ")" | ":" | "," | "->" | "=" => return None,
            "refl" if prev == "by" && !matches!(next, "(" | "=") => return Some("keyword"),
            "data" if self.depth == 0 && next.starts_with(lex::word) && !self.known(text) => {
                (self.data, self.forms) = (true, true);
                return Some("keyword");
            }
            "def" if self.depth == 0 && next.starts_with(lex::word) && !self.known(text) => {
                self.defines = true;
                return Some("keyword");
            }
            "decreases" if (self.header && self.defines || self.first) && !self.known(text) => {
                self.measure = true;
                return Some("keyword");
            }
            "rank" if self.measure && next.starts_with(|c: char| c.is_ascii_digit()) => {
                self.measure = false;
                return Some("keyword");
            }
            "max" | "min" | "multiset" if self.measure && next == "(" => {
                return Some("function");
            }
            "terminates"
                if (self.data || self.defines) && self.known(next) && !self.known(text) =>
            {
                return Some("keyword");
            }
            "match" if self.data && self.depth > 0 && !self.known(text) => {
                return Some("keyword");
            }
            "is" if self.data && self.depth > 0 && self.known(next) => {
                return Some("keyword");
            }
            "." => return Some("keyword"),
            "true" | "false" => return Some("boolean"),
            _ if lex::reserved(text) => return Some("keyword"),
            _ if text.chars().all(|c| c.is_ascii_digit()) => return Some("number"),
            _ if !text.starts_with(|c: char| c.is_alphabetic() || c == '_') => {
                return Some("invalid");
            }
            _ => {}
        }
        if self.forms && self.depth > 0 {
            if !self.list {
                self.globals.insert(text, "function");
            } else if next == ":" {
                self.parts.insert(text);
                return Some("parameter");
            }
            return self.globals.get(text).copied();
        }
        match prev {
            "sort" | "data" => {
                self.globals.insert(text, "sort");
            }
            // Studio uses one function colour for both kinds of symbol.
            "function" | "predicate" => {
                self.globals.insert(text, "function");
            }
            "spec" | "def" => {
                let kind = if prev == "def" { "function" } else { "spec" };
                self.globals.insert(text, kind);
                self.parameters.insert(text, BTreeSet::new());
                self.scope = Some(text);
                self.header = true;
            }
            "proof" => {
                self.scope = Some(text);
                self.header = false;
            }
            _ => {
                if let Some(params) = self.scope.and_then(|name| self.parameters.get_mut(name)) {
                    if self.header && next == ":" {
                        params.insert(text);
                    }
                    if params.contains(text) && next != "(" && prev != ":" {
                        return Some("parameter");
                    }
                }
            }
        }
        let known = self.globals.get(text).copied();
        known.or_else(|| match next {
            "(" => self.parts.contains(text).then_some("function"),
            // A name that a heading gives.
            _ => ((self.data || self.defines) && self.depth > 0).then_some("parameter"),
        })
    }

    fn known(&self, name: &str) -> bool {
        self.globals.contains_key(name)
    }
}

#[derive(Default)]
struct Position {
    byte: usize,
    line: usize,
    column: usize,
}

impl Position {
    fn token(&mut self, source: &str, span: Span, kind: &str) -> Value {
        let mut gap = source[self.byte..span.start].chars().peekable();
        while let Some(ch) = gap.next() {
            if ch == '\r' || ch == '\n' {
                if ch == '\r' {
                    gap.next_if_eq(&'\n');
                }
                self.line += 1;
                self.column = 0;
            } else {
                self.column += 1;
            }
        }
        let start = self.column;
        self.byte = span.end;
        let length = source[span].chars().count();
        self.column += length;
        json!({"line":self.line, "start":start, "length":length, "kind":kind})
    }
}

/// Highlight a source buffer without checking it. Studio positions are
/// zero-based Unicode scalar columns, independent of the byte-based cursor.
pub fn tokens_json(source: &str) -> String {
    let mut comments = Vec::new();
    let Ok(tokens) = lex::tokens(source, |span| comments.push((span, "comment"))) else {
        return json!({"unit":"scalar","resolved":false,"tokens":[]}).to_string();
    };
    let mut names = Names::default();
    let mut resolved = true;
    let mut prev = "";
    // The trailing empty token supplies lookahead for the last real token.
    let mut marked = comments;
    for pair in tokens.windows(2) {
        let text = &source[pair[0].clone()];
        let kind = names.kind(prev, text, &source[pair[1].clone()]);
        if let Some(kind) = kind {
            resolved &= kind != "invalid";
            marked.push((pair[0].clone(), kind));
        } else if text.starts_with(|c: char| c.is_alphabetic() || c == '_') {
            resolved = false;
        }
        prev = text;
    }
    marked.sort_unstable_by_key(|(span, _)| span.start);
    let mut position = Position::default();
    let tokens = marked
        .into_iter()
        .map(|(span, kind)| position.token(source, span, kind))
        .collect::<Vec<_>>();
    json!({"unit":"scalar","resolved":resolved,"tokens":tokens}).to_string()
}
