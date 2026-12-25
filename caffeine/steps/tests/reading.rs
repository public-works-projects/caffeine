//! What the parser tests need the whole reply for.
use caffeine_steps::{check_source, tokens_json};
use serde_json::Value;

#[test]
fn a_prefix_iff_is_shown_as_a_keyword() {
    let source = "predicate α()\npredicate β()\nspec x { α() iff iff(β(), α()) }";
    let tokens: Value = serde_json::from_str(&tokens_json(source)).unwrap();
    let last_line = source.lines().last().unwrap().chars().collect::<Vec<_>>();
    let count = tokens["tokens"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|tok| {
            let start = tok["start"].as_u64().unwrap() as usize;
            tok["line"] == 2
                && tok["kind"] == "keyword"
                && last_line.get(start..start + 3) == Some(&['i', 'f', 'f'])
        })
        .count();
    assert_eq!(count, 2);
}

#[test]
fn exact_iff_fact_typechecks_and_both_operands_are_checked() {
    let source = "sort A\npredicate P(A)\npredicate Q(A)\n\
        spec identity(x: A) { (P(x) iff Q(x)) implies iff(P(x), Q(x)) }\n\
        proof identity { (P(x) iff Q(x)) implies iff(P(x), Q(x)) by lem(P(x) iff Q(x))\nclose }";
    let report = |src: &str| serde_json::from_str::<Value>(&check_source(src, 0)).unwrap();
    assert_eq!(report(source)["status"], "checked");
    for bad in [
        source.replace("P(x) iff", "x iff"),
        source.replace("iff(P(x), Q(x))", "iff(P(x), x)"),
    ] {
        assert_eq!(report(&bad)["status"], "invalid");
    }
}

#[test]
fn keyword_spans_count_characters() {
    let source = "predicate α()\nspec β { α() implies not false }";
    let report: Value = serde_json::from_str(&tokens_json(source)).unwrap();
    let tokens = report["tokens"].as_array().unwrap();
    let kind = |word: &str| {
        let line = source.lines().last().unwrap();
        let start = line[..line.find(word).unwrap()].chars().count();
        tokens
            .iter()
            .find(|tok| tok["line"] == 1 && tok["start"] == start)
            .unwrap()["kind"]
            .as_str()
            .unwrap()
    };
    assert_eq!(kind("not"), "keyword");
    assert_eq!(kind("false"), "boolean");
}
