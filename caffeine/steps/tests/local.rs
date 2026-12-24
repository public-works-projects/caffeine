#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const LOCAL: &str = include_str!("../../examples/steps/local.caf");
const PART: &str = "Q(a) implies R(a) by both(a)";
const SUPPLY: &str = "Q(a) by supply(a)";
const USE: &str = "R(a) by Q(a) implies R(a)";
const WHOLE: &str = "P(a) implies (Q(a) implies R(a))";

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap())).unwrap()
}

fn input(src: &str, line: &str, kind: &str) -> Value {
    let start = src.find(line).unwrap();
    json!({"start":start, "end":start+line.len(), "kind":kind})
}

#[test]
fn local_elimination_reports_the_first_whole_citation_and_premise() {
    let src = LOCAL
        .replace(PART, &format!("{PART}\n    {PART}"))
        .replace(SUPPLY, &format!("{SUPPLY}\n    {SUPPLY}"));
    let doc = check(&src);
    assert_eq!(doc["status"], "checked", "{doc}");
    assert_eq!(doc["specs"][0]["postulates"], json!(["both", "supply"]));
    let fact = &doc["scope"]["facts"][5];
    assert_eq!(fact["reason_kind"], "implication");
    assert_eq!(fact["reason"], "Q(a) implies R(a)");
    assert_eq!(
        fact["inputs"],
        json!([
            input(&src, SUPPLY, "premise"),
            input(&src, PART, "implication")
        ])
    );
}

#[test]
fn cite_multiple_conditions_for_partial_or_complete_elimination() {
    let whole = format!("{WHOLE} by both(a)");
    let partial = format!("Q(a) implies R(a) by {WHOLE}");
    let src = LOCAL
        .replace(PART, &format!("{whole}\n    {partial}"))
        .replace(USE, &format!("R(a) by {WHOLE}"));
    let doc = check(&src);
    assert_eq!(doc["status"], "checked", "{doc}");
    let facts = &doc["scope"]["facts"];
    let p = input(&src, "assume P(a)", "premise");
    let q = input(&src, SUPPLY, "premise");
    let i = input(&src, &whole, "implication");
    assert_eq!(facts[2]["inputs"], json!([p, i]));
    assert_eq!(facts[4]["inputs"], json!([p, q, i]));
    let skip = src.replace(&partial, &format!("P(a) implies R(a) by {WHOLE}"));
    assert_eq!(check(&skip)["status"], "open");
    assert!(
        check(&skip)["error"]["message"]
            .as_str()
            .unwrap()
            .contains("needs Q(a)")
    );
}

#[test]
fn late_checked_facts_open_but_unwritten_and_future_facts_are_unavailable() {
    assert_eq!(
        check(&LOCAL.replace(PART, &format!("{WHOLE} by both(a)")))["status"],
        "checked"
    );
    for src in [
        LOCAL.replace(PART, ""),
        LOCAL
            .replace(PART, "")
            .replace(USE, &format!("{USE}\n    {PART}")),
        format!(
            "{LOCAL}\nspec other(a: A) {{ P(a) implies R(a) }}\nproof other {{\nassume P(a)\n{SUPPLY}\n{USE}\nclose\n}}"
        ),
    ] {
        let doc = check(&src);
        assert_eq!(doc["status"], "open", "{doc}");
        assert_eq!(
            doc["error"]["message"],
            "Still need Q(a) implies R(a) before using it"
        );
    }
    let doc = check(&LOCAL.replace(SUPPLY, ""));
    assert_eq!(doc["error"]["message"], "Q(a) implies R(a) needs Q(a)");
    assert_eq!(doc["scope"]["facts"].as_array().unwrap().len(), 2);
}

#[test]
fn malformed_citation_unchanged_copy_and_wrong_result_are_invalid() {
    for line in [
        "R(a) by Q(x) implies R(a)",
        "R(a) by Q(a) implies R(a, a)",
        "Q(a) implies R(a) by Q(a) implies R(a)",
        "P(a) by Q(a) implies R(a)",
    ] {
        let doc = check(&LOCAL.replace(USE, line));
        assert_eq!(doc["status"], "invalid", "{doc}");
        assert_eq!(doc["specs"], json!([]));
    }
}

#[test]
fn equality_antecedent_is_part_of_the_citation() {
    let src = "sort A
predicate P(A)
postulate spec r(x: A) { x = x implies P(x) }
spec trial(a: A) { P(a) }
proof trial {
    a = a implies P(a) by r(a)
    a = a by refl
    P(a) by a = a implies P(a)
    close
}";
    assert_eq!(check(src)["status"], "checked");
    assert_eq!(check(&src.replace("a = a by refl", ""))["status"], "open");
}
