#![forbid(unsafe_code)]
use caffeine_steps::check_source;
use serde_json::{Value, json};

const PARTS: &str = include_str!("../../examples/steps/parts.caf");
const EITHER: &str = include_str!("../../examples/steps/either.caf");
const BASE: &str = "predicate P() predicate Q() predicate R() predicate S()";

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap())).unwrap()
}

fn entails(f: &str, g: &str) -> Value {
    check(&format!(
        "{BASE} spec trial {{ {f} implies ({g}) }} proof trial {{ assume {f}\nclose }}"
    ))
}

#[test]
fn splits_only_after_the_whole_line_and_preserves_origin() {
    let r = check(PARTS);
    assert_eq!(r["checked"], true, "{r}");
    let s = &r["scope"];
    assert_eq!(s["goals"].as_array().unwrap().len(), 3);
    assert!(
        s["goals"]
            .as_array()
            .unwrap()
            .iter()
            .all(|g| g["met"] == true)
    );
    assert_eq!(s["conjunctions"][0]["reason"], "pair(a)");
    assert_eq!(s["conjunctions"][0]["needed"], json!(["P(a)"]));
    let facts = &s["facts"];
    assert_eq!(facts[1]["formula"], "Q(a)");
    assert_eq!(facts[2]["formula"], "R(a)");
    assert_eq!(facts[1]["span"], facts[2]["span"]);
    assert_eq!(facts[2]["part"], 1);
    assert_eq!(facts[3]["needed"], json!(["P(a)", "Q(a) and R(a)"]));
    assert_eq!(facts[3]["witnesses"], json!(["P(a)", "Q(a) and R(a)"]));
    assert_eq!(
        facts[3]["inputs"][1]["start"],
        PARTS.find("Q(a) and R(a) by pair(a)").unwrap()
    );
    let before: Value =
        serde_json::from_str(&check_source(PARTS, PARTS.rfind("pair(a)").unwrap())).unwrap();
    assert_eq!(before["scope"]["facts"].as_array().unwrap().len(), 1);
    assert_eq!(before["scope"]["conjunctions"], json!([]));
    assert!(
        before["scope"]["goals"]
            .as_array()
            .unwrap()
            .iter()
            .all(|g| g["met"] == false)
    );
    let after: Value =
        serde_json::from_str(&check_source(PARTS, PARTS.rfind("close").unwrap() + 5)).unwrap();
    let goals = after["scope"]["goals"].as_array().unwrap();
    assert_eq!(
        goals.len(),
        before["scope"]["goals"].as_array().unwrap().len()
    );
    assert!(goals.iter().all(|g| g["met"] == true));
}

#[test]
fn introduction_records_only_the_successful_side() {
    let r = check(EITHER);
    assert_eq!(r["checked"], true, "{r}");
    assert_eq!(r["scope"]["goals"][1]["witnesses"][0]["formula"], "P(a)");
    let r = entails("P() and Q()", "(P() and R()) or Q()");
    let facts = r["scope"]["goals"][0]["witnesses"].as_array().unwrap();
    assert_eq!(facts.len(), 1);
    assert_eq!(facts[0]["formula"], "Q");
    let r = entails("P() and (P() or Q())", "P() or Q()");
    assert_eq!(r["scope"]["goals"][0]["witnesses"][0]["formula"], "P or Q");
}

#[test]
fn disjunction_is_opaque_but_alternatives_can_reorder() {
    for goal in ["P() or (Q() or R())", "P() or Q() or R()"] {
        assert_eq!(entails("P() or Q()", goal)["status"], "checked", "{goal}");
    }
    for goal in ["P()", "Q()"] {
        assert_eq!(entails("P() or Q()", goal)["status"], "open", "{goal}");
    }
    let reordered = format!(
        "{BASE} postulate spec either {{ P() or Q() }}
        spec test {{ Q() or P() }} proof test {{ P() or Q() by either()\nclose }}"
    );
    assert_eq!(check(&reordered)["checked"], true);
    assert_eq!(
        entails("P() or Q()", "(P() or Q()) or R()")["checked"],
        true
    );
    assert_eq!(entails("P()", "P() or Q() and R()")["checked"], true);
    assert_eq!(entails("P()", "(P() or Q()) and R()")["status"], "open");
    assert_eq!(
        entails("P() and (Q() and R())", "R() and (Q() and R())")["checked"],
        true
    );
    assert_eq!(entails("P()", "Q() or R()")["status"], "open");
}

#[test]
fn every_part_is_required_and_a_projection_is_a_separate_choice() {
    let one = PARTS.replace("Q(a) and R(a) by pair", "Q(a) by pair");
    let r = check(&one);
    assert_eq!(r["status"], "open", "{r}");
    assert_eq!(r["error"]["message"], "Still need R(a) before close");
    assert_eq!(r["scope"]["goals"][1]["met"], false);
    assert_eq!(r["scope"]["goals"][2]["met"], true);
    assert_eq!(
        check(&one.replace("Q(a) by pair", "S(a) by pair"))["checked"],
        false
    );
    assert_eq!(
        check(&one.replace("Q(a) by pair", "R(a) and Q(a) by pair"))["checked"],
        true
    );
    assert_eq!(
        check(&PARTS.replace("Q(a) and R(a) by pair", "Q(a) and S(a) by pair"))["checked"],
        false
    );
    assert_eq!(
        check(&PARTS.replace("Q(a) and R(a) by pair(a)", ""))["status"],
        "open"
    );
}

#[test]
fn grouped_conditions_can_consume_any_supported_subset() {
    let trial = |h: &str, result: &str| {
        check(&format!(
            "{BASE}
        postulate spec rule {{ (P() and (Q() and R())) implies S() }}
        spec trial {{ {h} implies ({result}) }} proof trial {{ assume {h}
        {result} by rule()
        close }}"
        ))
    };
    for (h, goal) in [
        ("Q()", "(P() and R()) implies S()"),
        ("P()", "Q() implies (R() implies S())"),
        ("P()", "(Q() and R()) implies S()"),
        ("Q() and P()", "R() implies S()"),
        ("R() and Q() and P()", "S()"),
    ] {
        assert_eq!(trial(h, goal)["checked"], true, "{h} {goal}");
    }
    for (h, goal) in [("P()", "R() implies S()"), ("Q() and R()", "S()")] {
        assert_eq!(trial(h, goal)["checked"], false, "{h} {goal}");
    }
}

#[test]
fn repeated_conditions_report_shared_actual_witnesses_and_a_restatement_notice() {
    let src = format!(
        "{BASE}
        postulate spec rule {{ ((R() or (P() and Q())) and (R() or (P() and Q()))) implies S() }}
        spec trial {{ (Q() and P() and S()) implies S() }}
        proof trial {{ assume Q() and P() and S()
        S() by rule()
        close }}"
    );
    let reply = check(&src);
    assert_eq!(reply["checked"], true, "{reply}");
    let fact = &reply["scope"]["tree"]["facts"][4];
    assert_eq!(fact["witnesses"], json!(["Q and P and S"]));
    assert_eq!(fact["partners"], json!([[0]]));
    assert_eq!(fact["inputs"][1]["kind"], "rule");
    assert_eq!(fact["notices"][0]["code"], "already_in_scope");
    let novel = src.replace("Q() and P() and S()", "Q() and P()");
    assert_eq!(check(&novel)["status"], "checked");
    assert_eq!(
        check(&novel.replace("Q() and P()", "Q()"))["status"],
        "open"
    );
}

#[test]
fn local_condition_and_disjunctive_result_respect_scope() {
    let src = format!(
        "{BASE} postulate spec rules {{ ((P() and (Q() or S())) implies R()) and P() }}
        spec trial {{ Q() implies R() }}
        proof trial {{ assume Q()
        ((P() and (Q() or S())) implies R()) and P() by rules()
        R() by (P() and (Q() or S())) implies R()
        close }}"
    );
    let reply = check(&src);
    assert_eq!(reply["checked"], true, "{reply}");
    let fact = &reply["scope"]["tree"]["facts"][4];
    assert_eq!(fact["reading"], "wide");
    assert_eq!(fact["cited"], json!([1]));
    assert_eq!(fact["partners"], json!([[0]]));
    assert_eq!(fact["support"], json!([0]));
    assert_eq!(
        check(&src.replace("R() by (P() and (Q() or S())) implies R()", ""))["status"],
        "checked"
    );
    let stored = format!(
        "{BASE} postulate spec either {{ P() or Q() }}
        spec trial {{ P() }} proof trial {{ P() or Q() by either()
        close }}"
    );
    assert_eq!(check(&stored)["status"], "open");
    assert_eq!(
        check(&stored.replace("P() or Q() by either()", "P() by either()"))["checked"],
        false
    );
}

#[test]
fn distribution_accepts_each_consequent_and_still_checks_every_child() {
    let src = format!(
        "{BASE} postulate spec conditional {{ P() implies (Q() and R()) }}
        spec trial {{ S() implies (P() implies Q()) }} proof trial {{ assume S()
        P() implies Q() by conditional()
        close }}"
    );
    assert_eq!(check(&src)["status"], "checked");
    assert_eq!(
        check(&src.replace("P() implies Q()", "Q() implies R()"))["status"],
        "open"
    );
    assert_eq!(
        check(&PARTS.replace("Q(x) or R(x)", "Q(x) or unknown(x)"))["status"],
        "invalid"
    );
    assert_eq!(
        check(&EITHER.replace("assume P(a) and Q(a)", "assume P(a)"))["checked"],
        false
    );
    assert_eq!(
        check(&EITHER.replace("and Q(a)) implies", "and (Q(a) implies R(a))) implies"))["checked"],
        false
    );
    assert_eq!(
        check(&EITHER.replace("and Q(a)) implies", "and ) implies"))["checked"],
        false
    );
}

#[test]
fn independently_dividing_two_alternatives_requires_an_explicit_cover() {
    let disjunctions = format!(
        "{BASE} predicate T()
        postulate spec pq {{ P() or Q() }}
        postulate spec rs {{ R() or S() }}"
    );
    let opening = "spec t { T() } proof t {
        P() or Q() by pq()
        R() or S() by rs()";
    let goal = "T() by P() or Q()\nclose }";
    let grouped = format!(
        "{disjunctions}
        postulate spec bundled {{ ((P() or Q()) and (R() or S())) implies T() }}
        {opening}
        ((P() or Q()) and (R() or S())) implies T() by bundled()
        {goal}"
    );
    assert_eq!(check(&grouped)["status"], "checked");

    let mut rules = String::new();
    let mut lines = String::new();
    for (i, (a, b)) in [("P", "R"), ("P", "S"), ("Q", "R"), ("Q", "S")]
        .into_iter()
        .enumerate()
    {
        let relation = format!("({a}() and {b}()) implies T()");
        rules += &format!("postulate spec r{i} {{ {relation} }}\n");
        lines += &format!("{relation} by r{i}()\n");
    }
    let flat = format!("{disjunctions}\n{rules}{opening}\n{lines}{goal}");
    let result = check(&flat);
    assert_eq!(result["status"], "open", "{result}");
    assert_eq!(
        result["error"]["span"]["start"],
        flat.find("T() by P() or Q()").unwrap()
    );
}

#[test]
fn opening_one_goal_preserves_the_root_sibling() {
    let source = format!(
        "{BASE} spec trial {{ (P() implies Q()) and R() }} proof trial {{ assume P()
        close }}"
    );
    assert_eq!(
        check(&source)["error"]["message"],
        "Still need R before close"
    );
}
