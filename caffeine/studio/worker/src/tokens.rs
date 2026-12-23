//! Highlighting tokens for one source text, as JSON.
//!
//! Lexical kinds come from the language's own tokenizer, so they survive text
//! that does not parse. When the text does parse, identifiers are also coloured by
//! looking their spelling up among the document's declarations; that lookup
//! ignores scope. The words the parser took as part of a proof's split, which
//! are names anywhere else, are keywords where it took them so.

use std::collections::HashMap;

use caffeine_front::parser::{Document, LexemeKind, reserved, tokenize};
use caffeine_kernel::syntax::{DeclKind, Param, division};
use serde_json::{Value, json};

type Names = HashMap<String, &'static str>;

/// `{"unit": "scalar", "tokens": [{"line", "start", "length", "kind"}]}`,
/// zero-based, in source order.
pub fn tokens_json(source: &str) -> String {
    let document = caffeine_front::parser::parse(source).ok();
    let names = document.as_ref().map(names);
    let parsed = |asks: fn(&Document, usize) -> bool, start| {
        (document.as_ref()).is_some_and(|document| asks(document, start))
    };
    let tokens: Vec<Value> = tokenize(source)
        .into_iter()
        .filter_map(|lexeme| {
            let kind = match lexeme.kind {
                _ if parsed(Document::contextual_keyword, lexeme.start) => "keyword",
                LexemeKind::Name if parsed(Document::builtin_sort, lexeme.start) => "sort",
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

/// The one word the Steps checker reads as a keyword that the language's
/// tokenizer takes for a name. Its `by` and `close` are reserved already.
const STEPS_WORD: &str = "assume";

/// The same for a text the Steps checker is to read. Its crate offers no
/// tokenizer and the language's parser does not read its proofs, so the
/// kinds are the lexical ones alone: no name is looked up, and nothing
/// here knows the shape of a line.
pub fn steps_tokens_json(source: &str) -> String {
    let tokens: Vec<Value> = tokenize(source)
        .into_iter()
        .filter_map(|lexeme| {
            let kind = match lexeme.kind {
                LexemeKind::Comment => "comment",
                LexemeKind::Number => "number",
                LexemeKind::Attribute => "string",
                LexemeKind::Invalid => "invalid",
                LexemeKind::Symbol => return None,
                LexemeKind::Name if lexeme.text == STEPS_WORD => "keyword",
                LexemeKind::Name => word_kind(lexeme.text, None)?,
            };
            Some(json!({
                "line": lexeme.line,
                "start": lexeme.column,
                "length": lexeme.length,
                "kind": kind,
            }))
        })
        .collect();
    json!({ "unit": "scalar", "resolved": false, "tokens": tokens }).to_string()
}

/// `true` and `false` are reserved words too, so they are tested first.
fn word_kind(word: &str, names: Option<&Names>) -> Option<&'static str> {
    match word {
        "true" | "false" => Some("boolean"),
        // The language's own division calls are reserved, and are functions.
        word if division::reserved(word) => Some("function"),
        word if reserved(word) => Some("keyword"),
        word => names?.get(word).copied(),
    }
}

/// Every declared spelling and its kind. Declarations win over parameters,
/// sort parameters and premise labels of the same spelling.
fn names(document: &Document) -> Names {
    let mut names = Names::new();
    let params = |params: &[Param], names: &mut Names| {
        for param in params {
            names.entry(param.name.clone()).or_insert("parameter");
        }
    };
    for decl in &document.decls {
        // The sorts a declaration is written over, as in `f[A, B]`.
        for sort in &decl.sort_params {
            names.entry(sort.clone()).or_insert("sort");
        }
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

    /// The kind of the token that starts at the first occurrence of `word`.
    fn kind_at(source: &str, word: &str) -> Option<String> {
        let before = &source[..source.find(word).unwrap()];
        let line = before.matches('\n').count() as u64;
        let start = before.rsplit('\n').next().unwrap().chars().count() as u64;
        let found = kinds(source).into_iter();
        let mut found = found.filter(|token| (token.0, token.1) == (line, start));
        found.next().map(|token| token.3)
    }

    /// The words of a split are keywords where the parser took them as
    /// such, and only there; a text that does not parse has none.
    #[test]
    fn the_words_of_a_split_are_keywords_where_the_parser_took_them_so() {
        let compare = include_str!("../../../examples/compare.caf");
        for word in ["compare(", "Less", "Equal", "Greater"] {
            assert_eq!(kind_at(compare, word).as_deref(), Some("keyword"), "{word}");
        }
        let ordered = include_str!("../../../examples/ordered.caf");
        assert_eq!(kind_at(ordered, "_ {").as_deref(), Some("keyword"));
        let broken = compare.replacen("Less", "Less Less", 1);
        assert_eq!(kind_at(&broken, "Less"), None);
    }

    /// Sort parameters and the sorts they are given are sorts wherever
    /// they stand; the brackets about them are symbols and have no token.
    #[test]
    fn the_sorts_in_brackets_are_sorts() {
        let text = include_str!("../../../examples/polymorphic.caf");
        for word in ["A]: A", "B](A)", "Int](n)", "Bool, Bool]"] {
            assert_eq!(kind_at(text, word).as_deref(), Some("sort"), "{word}");
        }
        assert_eq!(kind_at(text, "seed[A]").as_deref(), Some("function"));
        assert_eq!(kind_at(text, "id[Int]").as_deref(), Some("spec"));
        assert_eq!(kind_at(text, "[A]"), None);
        let rose = include_str!("../../../examples/rose.caf");
        assert_eq!(kind_at(rose, "A] = Nil").as_deref(), Some("sort"));
        assert_eq!(kind_at(rose, "Tree]").as_deref(), Some("sort"));
        assert_eq!(kind_at(rose, "Nil[Tree]").as_deref(), Some("constructor"));
    }

    /// The language's division calls are functions, by its own list of
    /// them; exact Real values are numbers and `Real` is a sort.
    #[test]
    fn division_calls_are_functions_and_real_values_are_numbers() {
        let text = include_str!("../../../examples/conventions.caf");
        for word in ["divTrunc(", "remTrunc(", "divFloor(", "modFloor("] {
            assert_eq!(kind_at(text, word).as_deref(), Some("function"), "{word}");
        }
        let real = include_str!("../../../examples/real.caf");
        assert_eq!(kind_at(real, "Real").as_deref(), Some("sort"));
        assert_eq!(kind_at(real, "1.0").as_deref(), Some("number"));
        let third =
            "spec third(x: Real) {\n    h: x >= 1/3\n    show x >= 0.125\n}\npostulate third\n";
        assert_eq!(kind_at(third, "1/3").as_deref(), Some("number"));
        assert_eq!(kind_at(third, "0.125").as_deref(), Some("number"));
    }

    /// A postulate written in one go is headed like any spec, after a
    /// keyword more.
    #[test]
    fn an_inline_postulate_is_headed_like_a_spec() {
        let twice = include_str!("../../../examples/twice.caf");
        assert!(twice.contains("postulate spec step(x: A)"), "{twice}");
        assert_eq!(kind_at(twice, "postulate").as_deref(), Some("keyword"));
        assert_eq!(kind_at(twice, "spec step").as_deref(), Some("keyword"));
        assert_eq!(kind_at(twice, "step(x").as_deref(), Some("spec"));
        assert_eq!(kind_at(twice, "x: A").as_deref(), Some("parameter"));
    }

    /// The words of a Steps proof are keywords, and the language's own
    /// reading of such a text has no `assume` and resolves no name.
    #[test]
    fn the_words_of_a_steps_proof_are_keywords() {
        let twice = include_str!("../../../examples/steps/twice.caf");
        let reply: Value = serde_json::from_str(&steps_tokens_json(twice)).unwrap();
        let keywords: Vec<&str> = (reply["tokens"].as_array().unwrap().iter())
            .filter(|token| token["kind"] == "keyword")
            .map(|token| {
                let line = twice.lines().nth(token["line"].as_u64().unwrap() as usize);
                let from = token["start"].as_u64().unwrap() as usize;
                &line.unwrap()[from..from + token["length"].as_u64().unwrap() as usize]
            })
            .collect();
        for word in [
            "assume",
            "by",
            "close",
            "postulate",
            "spec",
            "proof",
            "implies",
        ] {
            assert!(keywords.contains(&word), "{word} in {keywords:?}");
        }
        assert_eq!(keywords.iter().filter(|word| **word == "by").count(), 2);
        assert_eq!(kind_at(twice, "assume"), None);
        let own: Value = serde_json::from_str(&tokens_json(twice)).unwrap();
        assert_eq!(own["resolved"], false);
    }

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
        let source = "spec s() { true }\nproof s { decreases rank 0\n allow s\n match x { } }\n\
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
            "match",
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
