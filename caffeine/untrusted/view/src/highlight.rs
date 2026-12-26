//! Best-effort highlighting for an unfinished document. The scanner and
//! keyword set are shared with the reader. These hints never enter replay.
use caffeine_language::read::is_free;
use caffeine_language::{Span, WHOLE, lex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Names<'a> {
    globals: BTreeMap<&'a str, &'static str>,
    parameters: BTreeMap<&'a str, BTreeSet<&'a str>>,
    scope: Option<&'a str>,
    header: bool,
    // Whether it is that of `proof valid f(a, b)`, which gives names alone.
    names: bool,
    depth: usize,
    // Whether forms or `def spec` are in the file: only then are some words
    // more than names. And whether this is inside a data type.
    data: bool,
    defines: bool,
    // Whether `Int` means the whole numbers here, so that signs are no mistake.
    whole: bool,
    forms: bool,
    list: bool,
    parts: BTreeSet<&'a str>,
    // The first word of a proof in such a file, and what `decreases` lists.
    first: bool,
    measure: bool,
}

impl<'a> Names<'a> {
    fn kind(&mut self, prev: &str, text: &'a str, next: &str) -> Option<&'static str> {
        self.first = prev == "{" && self.depth == 1 && self.typed() && !self.forms;
        if matches!(text, "{" | "}" | "(" | ")" | ":" | "," | "->" | "=") {
            self.mark(text);
            return None;
        }
        if self.whole && matches!(text, "+" | "-" | "*" | "^" | "<" | ">") {
            return None;
        }
        self.word(prev, text, next).or_else(|| match self.forms {
            true if self.depth > 0 => self.part(text, next),
            _ => self.name(prev, text, next),
        })
    }

    fn typed(&self) -> bool {
        self.data || self.defines || self.whole
    }

    fn mark(&mut self, text: &str) {
        match text {
            "{" => {
                (self.measure, self.names) = (false, false);
                self.depth += 1;
                self.header = false;
            }
            "}" => {
                self.depth = self.depth.saturating_sub(1);
                if self.depth == 0 {
                    self.scope = None;
                    self.forms = false;
                }
                self.header = false;
            }
            "(" | ")" if self.forms => self.list = text == "(",
            _ => {}
        }
    }

    // A word that is no name here.
    fn word(&mut self, prev: &str, text: &'a str, next: &str) -> Option<&'static str> {
        let named = self.globals.contains_key(text);
        let name = next.starts_with(lex::word);
        let inside = self.depth > 0;
        // `decreases -n` and `decreases (a - b)*c`.
        let measured = name || self.whole && matches!(next, "-" | "(");
        Some(match text {
            "cases" if next == "{" && inside => "keyword",
            "unrestrict" if inside && lex::lift_keyword(next, named) => "keyword",
            "refl" if prev == "by" && !matches!(next, "(" | "=") => "keyword",
            "data" if !inside && name && !named => {
                (self.data, self.forms) = (true, true);
                (self.scope, self.header) = (None, false);
                "keyword"
            }
            "def" if !inside && name && !named => {
                self.defines = true;
                "keyword"
            }
            "decreases" if (self.header || self.first) && measured && !named && !declares(prev) => {
                self.measure = true;
                "keyword"
            }
            "rank" if self.measure && next.starts_with(|c: char| c.is_ascii_digit()) => {
                self.measure = false;
                "keyword"
            }
            "max" | "min" | "multiset" if self.measure && next == "(" => "function",
            "terminates" if self.typed() && self.globals.contains_key(next) && !named => "keyword",
            "match" if self.data && inside && !named => "keyword",
            "is" if self.data && inside && self.globals.contains_key(next) => "keyword",
            "valid" | "total" if prev == "proof" && !inside && name => {
                self.parameters.insert(text, BTreeSet::new());
                (self.scope, self.header, self.names) = (Some(text), true, true);
                "keyword"
            }
            "valid" | "total" if prev == "by" && inside && name && !named => "keyword",
            "let" if inside && name => "keyword",
            "numbers" | "multiplying" | "dividing" | "squaring"
                if self.whole && prev == "by" && !named =>
            {
                "keyword"
            }
            "." => "keyword",
            "true" | "false" => "boolean",
            _ if lex::reserved(text) => "keyword",
            _ if text.chars().all(|c| c.is_ascii_digit()) => "number",
            _ if !text.starts_with(|c: char| c.is_alphabetic() || c == '_') => "invalid",
            _ => return None,
        })
    }

    // A form of a data type, or a part of one.
    fn part(&mut self, text: &'a str, next: &str) -> Option<&'static str> {
        if !self.list {
            self.globals.insert(text, "function");
        } else if next == ":" {
            self.parts.insert(text);
            return Some("parameter");
        }
        self.globals.get(text).copied()
    }

    fn name(&mut self, prev: &str, text: &'a str, next: &str) -> Option<&'static str> {
        match prev {
            "sort" | "data" => {
                self.globals.insert(text, "sort");
                (self.scope, self.header) = (None, false);
            }
            // Studio uses one function colour for both kinds of symbol. A
            // `def spec` can have the name of its function and looks like it.
            "function" | "predicate" | "spec" => {
                if prev == "spec" {
                    self.globals.entry(text).or_insert("spec");
                } else {
                    self.globals.insert(text, "function");
                }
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
                    let given = next == ":" || self.names && matches!(next, "," | ")");
                    if self.header && given || prev == "let" {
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
}

fn declares(word: &str) -> bool {
    matches!(
        word,
        "sort" | "data" | "function" | "predicate" | "spec" | "proof"
    )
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
    let mut names = Names {
        whole: is_free(source, &tokens),
        ..Names::default()
    };
    if names.whole {
        names.globals.insert(WHOLE, "sort");
    }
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
