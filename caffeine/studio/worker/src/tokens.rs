//! Highlighting tokens for one source text, as JSON.
//!
//! Lexical kinds come from the language's own tokenizer, so they survive text
//! that does not parse. When the text does parse, identifiers are also coloured by
//! looking their spelling up among the document's declarations; that lookup
//! ignores scope.

use std::collections::HashMap;

use caffeine_front::parser::{Document, LexemeKind, reserved, tokenize};
use caffeine_kernel::syntax::{DeclKind, Param};
use serde_json::{Value, json};

type Names = HashMap<String, &'static str>;

/// `{"unit": "scalar", "tokens": [{"line", "start", "length", "kind"}]}`,
/// zero-based, in source order.
pub fn tokens_json(source: &str) -> String {
    let names = caffeine_front::parser::parse(source)
        .ok()
        .map(|document| names(&document));
    let tokens: Vec<Value> = tokenize(source)
        .into_iter()
        .filter_map(|lexeme| {
            let kind = match lexeme.kind {
                LexemeKind::Comment => "comment",
                LexemeKind::Number => "number",
                LexemeKind::Attribute => "string",
                LexemeKind::Invalid => "invalid",
                LexemeKind::Symbol => return None,
                LexemeKind::Name => word_kind(lexeme.text, names.as_ref())?,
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

/// `true` and `false` are reserved words too, so they are tested first.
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
            // A named statement is a spec whatever justifies it.
            DeclKind::Axiom(..) | DeclKind::Theorem { .. } => continue,
            DeclKind::Data(constructors) => {
                for constructor in constructors {
                    names.insert(constructor.name.clone(), "constructor");
                }
                "sort"
            }
        };
        names.insert(decl.name.clone(), kind);
    }
    for name in &document.spec_names {
        names.insert(name.clone(), "spec");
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
        let found =
            kinds("// 𝔸\nsort A\npredicate P(A)\nspec r(x: A) {\n    P(x)\n}\npostulate r\n");
        let expect = [
            (0, 0, 4, "comment"),
            (1, 0, 4, "keyword"),
            (1, 5, 1, "sort"),
            (2, 0, 9, "keyword"),
            (2, 10, 1, "function"),
            (2, 12, 1, "sort"),
            (3, 0, 4, "keyword"),
            (3, 5, 1, "spec"),
            (3, 7, 1, "parameter"),
            (3, 10, 1, "sort"),
            (4, 4, 1, "function"),
            (4, 6, 1, "parameter"),
            (6, 0, 9, "keyword"),
            (6, 10, 1, "spec"),
        ];
        let expect: Vec<_> = expect
            .iter()
            .map(|&(l, s, n, k)| (l, s, n, k.to_owned()))
            .collect();
        assert_eq!(found, expect);
    }

    /// A spec has one kind whether it is postulated, proved or an equation
    /// of a definition.
    #[test]
    fn every_named_spec_has_the_same_kind() {
        let source = "sort A\nfunction f(A) -> A\nspec p(x: A) { f(x) = x }\npostulate p\n\
                      spec q(x: A) { f(x) = x }\nproof q {\n    allow p\n    use p(x)\n    close\n}\n\
                      function double(Int) -> Int\nspec double_eq(x: Int) { double(x) = x + x }\n\
                      defined double by double_eq\n";
        let found = kinds(source);
        let at = |line: u64, start: u64| {
            let token = found.iter().find(|t| t.0 == line && t.1 == start);
            token.map(|t| t.3.as_str())
        };
        let names = [
            (2, 5),
            (3, 10),
            (4, 5),
            (5, 6),
            (6, 10),
            (7, 8),
            (11, 5),
            (12, 18),
        ];
        for (line, start) in names {
            assert_eq!(at(line, start), Some("spec"), "line {line}: {found:?}");
        }
    }

    /// The words of the redesigned forms are keywords because the language
    /// reserves them; this file names none of them.
    #[test]
    fn the_words_of_the_new_forms_are_keywords() {
        let source = "spec s() { true }\nproof s { decreases rank 0\n allow s\n cases x { } }\n\
                      postulate p\ntodo t\ndefined f by g\n";
        let reply: Value = serde_json::from_str(&tokens_json(source)).unwrap();
        let lines: Vec<&str> = source.lines().collect();
        let keywords: Vec<String> = (reply["tokens"].as_array().unwrap().iter())
            .filter(|token| token["kind"] == "keyword")
            .map(|token| {
                let at = |key: &str| token[key].as_u64().unwrap() as usize;
                let line = lines[at("line")];
                line.chars().skip(at("start")).take(at("length")).collect()
            })
            .collect();
        let expect = [
            "spec",
            "proof",
            "decreases",
            "rank",
            "allow",
            "cases",
            "postulate",
            "todo",
            "defined",
            "by",
        ];
        assert_eq!(keywords, expect);
    }

    /// `arith` is reserved by the language, and its tokenizer gives a minus
    /// sign a token of its own, so a negative literal's number is its digits.
    #[test]
    fn arith_is_a_keyword_and_a_minus_sign_is_no_part_of_a_number() {
        let found = kinds("arith a: x - 1 < -2 by norm\n");
        let brief: Vec<_> = found.iter().map(|t| (t.1, t.2, t.3.as_str())).collect();
        assert!(brief.contains(&(0, 5, "keyword")), "{brief:?}");
        assert!(brief.contains(&(13, 1, "number")), "{brief:?}");
        assert!(brief.contains(&(18, 1, "number")), "{brief:?}");
        assert!(brief.contains(&(20, 2, "keyword")), "{brief:?}");
        assert!(!brief.iter().any(|t| t.0 == 11 || t.0 == 17), "{brief:?}");
    }

    #[test]
    fn keywords_survive_text_that_does_not_parse() {
        let found = kinds("sort A\nspec r(x: A) {\n    P(x) implies 12\n");
        let kinds: Vec<&str> = found.iter().map(|t| t.3.as_str()).collect();
        assert_eq!(kinds, ["keyword", "keyword", "keyword", "number"]);
    }

    #[test]
    fn invalid_fragments_and_literals_are_marked() {
        let found =
            kinds("sort A // \u{e9}\nconstant c: A = tru\u{20ac} true \"open\n@x(\"s\") 7\n");
        let brief: Vec<_> = found
            .iter()
            .map(|t| (t.0, t.1, t.2, t.3.as_str()))
            .collect();
        assert!(brief.contains(&(0, 7, 4, "comment")));
        assert!(brief.contains(&(1, 19, 1, "invalid")));
        assert!(brief.contains(&(1, 21, 4, "boolean")));
        assert!(brief.contains(&(1, 26, 5, "invalid")));
        assert!(brief.iter().any(|t| t.0 == 2 && t.3 == "string"));
        assert!(brief.contains(&(2, 8, 1, "number")));
    }
}
