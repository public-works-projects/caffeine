//! Highlighting tokens for one source text, as JSON.
//!
//! Lexical kinds come from the tolerant scanner, so they survive text that
//! does not parse. When the text does parse, identifiers are also coloured by
//! looking their spelling up among the document's declarations; that lookup
//! ignores scope.

use std::collections::HashMap;

use caffeine_front::parser::Document;
use caffeine_kernel::syntax::{DeclKind, Param};
use serde_json::{Value, json};

use crate::lexer::{Class, lex};

/// The parser's reserved words (`reserved` in caffeine-front's parser.rs,
/// which is private), without `true` and `false`.
fn reserved(word: &str) -> bool {
    matches!(
        word,
        "sort"
            | "constant"
            | "function"
            | "predicate"
            | "data"
            | "def"
            | "rule"
            | "theorem"
            | "show"
            | "trigger"
            | "no_pattern"
            | "induction"
            | "with"
            | "use"
            | "close"
            | "forall"
            | "exists"
            | "not"
            | "and"
            | "or"
            | "implies"
            | "if"
            | "then"
            | "else"
            | "unless"
    )
}

type Names = HashMap<String, &'static str>;

/// `{"unit": "scalar", "tokens": [{"line", "start", "length", "kind"}]}`,
/// zero-based, in source order.
pub fn tokens_json(source: &str) -> String {
    let names = caffeine_front::parser::parse(source)
        .ok()
        .map(|document| names(&document));
    let tokens: Vec<Value> = lex(source)
        .into_iter()
        .filter_map(|lexeme| {
            let kind = match lexeme.class {
                Class::Comment => "comment",
                Class::Number => "number",
                Class::Attribute => "string",
                Class::Word => word_kind(lexeme.text, names.as_ref())?,
            };
            Some(json!({
                "line": lexeme.line,
                "start": lexeme.column,
                "length": lexeme.length,
                "kind": kind,
            }))
        })
        .collect();
    json!({ "unit": "scalar", "resolved": names.is_some(), "tokens": tokens }).to_string()
}

fn word_kind(word: &str, names: Option<&Names>) -> Option<&'static str> {
    match word {
        "true" | "false" => Some("boolean"),
        "Int" => Some("sort"),
        word if reserved(word) => Some("keyword"),
        word => names?.get(word).copied(),
    }
}

/// Every declared spelling and its kind. Declarations win over parameters and
/// premise labels of the same spelling.
fn names(document: &Document) -> Names {
    let mut names = Names::new();
    let params = |params: &[Param], names: &mut Names| {
        for param in params {
            names.entry(param.name.clone()).or_insert("parameter");
        }
    };
    for decl in &document.decls {
        match &decl.kind {
            DeclKind::Def(list, _, _) | DeclKind::Axiom(list, _) => params(list, &mut names),
            DeclKind::Theorem {
                params: list,
                requires,
                ..
            } => {
                params(list, &mut names);
                for (label, _) in requires {
                    names.entry(label.clone()).or_insert("label");
                }
            }
            DeclKind::Sort | DeclKind::Function(..) | DeclKind::Data(_) => {}
        }
    }
    for decl in &document.decls {
        let kind = match &decl.kind {
            DeclKind::Sort => "sort",
            DeclKind::Function(..) | DeclKind::Def(..) => "function",
            DeclKind::Axiom(..) => "rule",
            DeclKind::Theorem { .. } => "theorem",
            DeclKind::Data(constructors) => {
                for constructor in constructors {
                    names.insert(constructor.name.clone(), "constructor");
                }
                "sort"
            }
        };
        names.insert(decl.name.clone(), kind);
    }
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(source: &str) -> Vec<(u64, u64, u64, String)> {
        let reply: Value = serde_json::from_str(&tokens_json(source)).unwrap();
        reply["tokens"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| {
                let number = |key: &str| t[key].as_u64().unwrap();
                (
                    number("line"),
                    number("start"),
                    number("length"),
                    t["kind"].as_str().unwrap().to_owned(),
                )
            })
            .collect()
    }

    #[test]
    fn names_are_coloured_when_the_text_parses() {
        let found = kinds("// 𝔸\nsort A\npredicate P(A)\nrule r(x: A) {\n    P(x)\n}\n");
        let expect = [
            (0, 0, 4, "comment"),
            (1, 0, 4, "keyword"),
            (1, 5, 1, "sort"),
            (2, 0, 9, "keyword"),
            (2, 10, 1, "function"),
            (2, 12, 1, "sort"),
            (3, 0, 4, "keyword"),
            (3, 5, 1, "rule"),
            (3, 7, 1, "parameter"),
            (3, 10, 1, "sort"),
            (4, 4, 1, "function"),
            (4, 6, 1, "parameter"),
        ];
        let expect: Vec<_> = expect
            .iter()
            .map(|&(l, s, n, k)| (l, s, n, k.to_owned()))
            .collect();
        assert_eq!(found, expect);
    }

    #[test]
    fn keywords_survive_text_that_does_not_parse() {
        let found = kinds("sort A\nrule r(x: A) {\n    P(x) implies 12\n");
        let kinds: Vec<&str> = found.iter().map(|t| t.3.as_str()).collect();
        assert_eq!(kinds, ["keyword", "keyword", "keyword", "number"]);
    }
}
