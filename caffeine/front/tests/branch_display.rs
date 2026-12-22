#![forbid(unsafe_code)]

use caffeine_front::{
    parser::{parse, reserved, tokenize},
    service::{check_source, scope_source},
};
use serde_json::{Value, json};

const IF: &str = include_str!("../../examples/conditional.caf");
const ORDERED: &str = include_str!("../../examples/ordered.caf");
const COMPARE: &str = include_str!("../../examples/compare.caf");

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

#[test]
fn all_three_forms_check_and_require_the_guarded_working() {
    for source in [IF, ORDERED, COMPARE] {
        assert_eq!(check(source)["status"], "checked", "{source}");
    }
    let open = check(&IF.replace(" or not Ready(x)", ""));
    assert_eq!(open["error"]["case"], "else");
    assert_eq!(open["error"]["other_arms"], json!([]));
    let at = IF.lines().position(|l| l.contains("if Ready")).unwrap();
    assert_eq!(open["error"]["line"], at + 1);
    assert_eq!(open["error"]["column"], 5);
    assert_eq!(
        check(&ORDERED.replace("use archive(x)", ""))["error"]["case"],
        "_"
    );
    assert_eq!(
        check(&COMPARE.replace("Less { close a < b }", "Less { close b < a }"))["error"]["case"],
        "Less"
    );
}

#[test]
fn only_keyword_occurrences_are_marked_in_parsed_source() {
    let source = format!(
        "// λ\nconstant compare: Int\nconstant _: Int\ndata Order = Less | Equal | Greater\n{ORDERED}\n{COMPARE}"
    );
    let parsed = parse(&source).unwrap();
    let mut found = vec![];
    for token in tokenize(&source) {
        if parsed.contextual_keyword(token.start) {
            assert!(!reserved(token.text));
            assert!(!parsed.contextual_keyword(token.start + 1));
            found.push(token.text);
        }
    }
    assert_eq!(found, ["_", "compare", "Less", "Equal", "Greater"]);
}

#[test]
fn guard_abbreviations_keep_polarity_and_source_binding() {
    for (guard, positive, negative) in [
        ("true", "true", "not true"),
        ("false", "false", "true"),
        ("not P(x)", "not P(x)", "not not P(x)"),
        ("P(x) or P(x)", "(P(x) or P(x))", "not (P(x) or P(x))"),
    ] {
        let source = format!(
            "predicate P(Int)\nspec visible(x: Int) {{ true }}\nproof visible {{\n    if {guard} {{ close }} else {{ close }}\n    close\n}}"
        );
        for (offset, expected) in source
            .match_indices("close")
            .map(|(at, _)| at)
            .zip([positive, negative])
        {
            let reply: Value = serde_json::from_str(&scope_source(&source, offset)).unwrap();
            let fact = &reply["facts"][0];
            assert_eq!(fact["text"], expected, "{reply}");
            let at = source.find("if ").unwrap() + 3;
            assert_eq!(fact["span"], json!(at..at + guard.len()));
            assert!(
                parse(&source.replace(&format!("if {guard}"), &format!("if {expected}"))).is_ok()
            );
        }
    }
}
