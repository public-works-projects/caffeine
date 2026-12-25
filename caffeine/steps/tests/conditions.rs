#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const BOTH: &str = include_str!("../../examples/steps/both.caf");
const WHOLE: &str = "P(a) implies (Q(a) implies R(a)) by both(a)";
const PART: &str = "Q(a) implies R(a) by both(a)";
const SUPPLY: &str = "Q(a) by supply(a)";
const FULL: &str = "    R(a) by both(a)";

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap())).unwrap()
}

fn text<'a>(src: &'a str, range: &Value) -> &'a str {
    let at = |k: &str| range[k].as_u64().unwrap() as usize;
    &src[at("start")..at("end")]
}

fn inputs<'a>(src: &'a str, fact: &Value) -> Vec<&'a str> {
    let inputs = fact["inputs"].as_array().unwrap();
    assert_eq!(inputs.last().unwrap()["kind"], "rule");
    inputs[..inputs.len() - 1]
        .iter()
        .map(|p| {
            assert_eq!(p["kind"], "premise");
            text(src, p)
        })
        .collect()
}

#[test]
fn whole_partial_and_full_applications_show_only_the_inputs_used() {
    let doc = check(BOTH);
    assert_eq!(doc["status"], "checked", "{doc}");
    assert_eq!(doc["specs"][0]["postulates"], json!(["both", "supply"]));
    let facts = &doc["scope"]["facts"];
    assert_eq!(facts[1]["formula"], "P(a) implies (Q(a) implies R(a))");
    assert_eq!(facts[1]["needed"], json!([]));
    assert!(inputs(BOTH, &facts[1]).is_empty());
    assert_eq!(facts[2]["formula"], "Q(a) implies R(a)");
    assert_eq!(facts[2]["needed"], json!(["P(a)"]));
    assert_eq!(inputs(BOTH, &facts[2]), ["assume P(a)"]);
    assert_eq!(facts[4]["formula"], "R(a)");
    assert_eq!(facts[4]["needed"], json!(["Q(a)", "P(a)"]));
    assert_eq!(inputs(BOTH, &facts[4]), [SUPPLY, "assume P(a)"]);
    for i in [1, 2, 4] {
        let rule = facts[i]["inputs"].as_array().unwrap().last().unwrap();
        assert!(text(BOTH, rule).starts_with("postulate spec both"));
    }
    let direct = BOTH.replace(WHOLE, "").replace(PART, "");
    assert_eq!(check(&direct)["checked"], true);
}

#[test]
fn missing_conditions_do_not_become_facts_via_an_implication() {
    let missing = BOTH.replace(SUPPLY, "");
    let doc = check(&missing);
    assert_eq!(doc["status"], "open");
    assert_eq!(doc["error"]["message"], "both(a) needs Q(a)");
    assert_eq!(text(&missing, &doc["error"]["span"]), FULL.trim());
    assert_eq!(doc["scope"]["facts"].as_array().unwrap().len(), 3);
    let empty = BOTH
        .replace("P(a) implies R(a) }", "R(a) }")
        .replace("assume P(a)", "");
    let doc = check(&empty);
    assert_eq!(doc["error"]["message"], "both(a) needs P(a)");
    assert_eq!(text(&empty, &doc["error"]["span"]), PART);
    assert_eq!(doc["scope"]["facts"].as_array().unwrap().len(), 1);
    assert_eq!(
        check(&empty.replace(PART, ""))["error"]["message"],
        "both(a) needs P(a)"
    );
}

#[test]
fn any_supported_residual_is_valid_but_the_conclusion_cannot_change() {
    for target in ["P(a) implies R(a)", "Q(a) implies (P(a) implies R(a))"] {
        let line = format!("    {target} by both(a)");
        let src = BOTH.replace(FULL, &format!("{line}\n{FULL}"));
        assert_eq!(check(&src)["status"], "checked");
    }
    let wrong = "P(a) implies (Q(a) implies P(a)) by both(a)";
    let src = BOTH.replace(FULL, wrong);
    let doc = check(&src);
    assert_eq!(doc["status"], "open", "{doc}");
    assert_eq!(
        doc["error"]["message"],
        "both(a) plays no part in reaching P(a) implies (Q(a) implies P(a))."
    );
    assert_eq!(text(&src, &doc["error"]["span"]), wrong);
    assert_eq!(doc["scope"]["facts"].as_array().unwrap().len(), 4);
    assert_eq!(doc["specs"], json!([]));
}

#[test]
fn repeated_conditions_reuse_the_first_available_witness_once() {
    let src = BOTH
        .replace(
            "P(x) implies (Q(x) implies R(x))",
            "Q(x) implies (P(x) implies (Q(x) implies R(x)))",
        )
        .replace(WHOLE, "")
        .replace(PART, "")
        .replace(SUPPLY, &format!("{SUPPLY}\n    {SUPPLY}"));
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    let result = &doc["scope"]["facts"][3];
    assert_eq!(inputs(&src, result), [SUPPLY, "assume P(a)"]);
    assert_eq!(result["inputs"][0]["start"], src.find(SUPPLY).unwrap());
}

#[test]
fn outer_assumption_preserves_the_entire_remaining_goal_and_its_range() {
    let src = BOTH
        .replace("P(a) implies R(a) }", "P(a) implies (Q(a) implies R(a)) }")
        .replace(SUPPLY, "")
        .replace(FULL, "")
        .replace(WHOLE, "");
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["goal"], "Q(a) implies R(a)");
    assert_eq!(
        text(&src, &doc["scope"]["goal_span"]),
        "(Q(a) implies R(a))"
    );
    assert_eq!(doc["specs"][0]["postulates"], json!(["both"]));
    let supplied = src.replace(PART, &format!("{SUPPLY}\n    {FULL}"));
    // The established R is itself an alternative of (not Q or R).
    assert_eq!(check(&supplied)["status"], "checked");
    assert_eq!(check(&src.replace(PART, "assume Q(a)"))["status"], "open");
}

#[test]
fn implication_use_may_be_left_to_close() {
    let local = BOTH.replace(FULL, "R(a) by Q(a) implies R(a)");
    assert_eq!(check(&local)["status"], "checked");
    assert_eq!(check(&BOTH.replace(FULL, ""))["status"], "checked");
    for reason in ["refl", "a = a"] {
        let src = BOTH.replace(PART, &format!("Q(a) implies R(a) by {reason}"));
        assert_eq!(check(&src)["checked"], false);
    }
}

#[test]
fn every_condition_is_sorted_and_subject_to_the_nesting_limit() {
    for src in [
        BOTH.replace("Q(x) implies", "Q(a) implies"),
        BOTH.replace("Q(a) implies", "Q(x) implies"),
        BOTH.replace("Q(x) implies", "Q(x, x) implies"),
    ] {
        assert_eq!(check(&src)["status"], "invalid");
    }
    let nested = |n| {
        format!(
            "{}P(x) implies R(x){}",
            "P(x) implies (".repeat(n),
            ")".repeat(n)
        )
    };
    let trial = |n| {
        BOTH.replace("P(x) implies (Q(x) implies R(x))", &nested(n))
            .replace(WHOLE, "")
            .replace(PART, "")
    };
    assert_eq!(check(&trial(39))["status"], "checked");
    assert_eq!(check(&trial(40))["status"], "unsupported");
}

#[test]
fn chains_in_statements_and_both_halves_of_a_line() {
    let owner = include_str!("../../examples/steps/chains.caf");
    assert_eq!(check(owner)["checked"], true);
    let open = include_str!("../../examples/steps/chains.open.caf");
    assert_eq!(check(open)["status"], "open");
    let flat = BOTH
        .replace("implies (Q(x) implies R(x))", "implies Q(x) implies R(x)")
        .replace("implies (Q(a) implies R(a))", "implies Q(a) implies R(a)");
    assert_eq!(check(&flat)["checked"], true);
}
