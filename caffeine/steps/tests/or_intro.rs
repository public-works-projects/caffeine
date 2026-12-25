#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const FILE: &str = include_str!("../../examples/steps/orIntro.caf");
const BAD: &str = include_str!("../../examples/steps/orIntro.open.caf");

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source, source.rfind("close").unwrap())).unwrap()
}

#[test]
fn introduction_uses_the_cited_disjunct_even_when_the_goal_is_already_met() {
    assert_eq!(BAD, FILE.replace("by P()", "by R()"));
    let good = check(FILE);
    assert_eq!(good["checked"], true, "{good}");
    let facts = good["scope"]["tree"]["facts"].as_array().unwrap();
    assert_eq!(facts.len(), 4);
    assert_eq!(facts[1]["formula"], "P");
    let row = &facts[3];
    assert_eq!(row["reading"], "wide");
    assert_eq!(row["reason_kind"], "wide");
    assert_eq!(row["scope"], 1);
    assert_eq!(row["support"], json!([0]));
    assert_eq!(row["reason"], "P");
    assert_eq!(row["cited"], json!([0]));
    assert_eq!(row["sources"], json!([0]));
    assert_eq!(row["partners"], json!([]));

    let bad = check(BAD);
    assert_eq!(bad["status"], "open", "{bad}");
    assert_eq!(
        bad["error"]["message"],
        "R plays no part in reaching P or Q."
    );
    assert_eq!(bad["scope"]["tree"]["facts"].as_array().unwrap().len(), 3);
    assert_eq!(
        check(&BAD.replace("P() or Q() by R()", ""))["checked"],
        true
    );
}

#[test]
fn either_side_or_a_whole_nested_alternative_can_supply_the_line() {
    for target in ["Q() or P()", "Q() or (R() or P())", "not not P() or Q()"] {
        let r = check(&FILE.replace("P() or Q()", target));
        assert_eq!(r["checked"], true, "{r}");
    }
    let compound = FILE
        .replace("P() or Q()", "Q() or (R() and P())")
        .replace("by P()", "by P() and R()");
    assert_eq!(check(&compound)["checked"], true);
    let grouped = FILE
        .replace("P() and R()", "(P() or R())")
        .replace("P() or Q()", "Q() or (R() or P())")
        .replace("by P()", "by P() or R()");
    assert_eq!(check(&grouped)["checked"], true);
}

#[test]
fn no_unrelated_child_or_future_fact_can_help_the_citation() {
    let covers_both_cuts = check(&FILE.replace("P() or Q()", "(P() and Q()) or R()"));
    assert_eq!(covers_both_cuts["status"], "checked", "{covers_both_cuts}");
    for target in [
        "(P() and Q()) or Q()",
        "(P() implies Q()) or R()",
        "not P() or R()",
    ] {
        assert_eq!(check(&FILE.replace("P() or Q()", target))["checked"], false);
    }
    assert_eq!(check(&FILE.replace("by P()", "by Q()"))["checked"], false);
    assert_eq!(
        check(
            &FILE
                .replace("    assume P() and R()\n", "")
                .replace("close", "assume P() and R()\n    close")
        )["checked"],
        false
    );
    let explicit_false = "predicate Q() predicate R()
        postulate spec r { R() }
        spec t { false implies Q() }
        proof t { assume false
        R() by r()
        false or Q() by false
        close }";
    assert_eq!(check(explicit_false)["checked"], true);
    // The goal is true by form. A line that cites R for it is still idle.
    let unwritten = explicit_false.replace("false or Q() by false", "");
    assert_eq!(check(&unwritten)["status"], "checked");
    let idle = explicit_false.replace("false or Q() by false", "false or Q() by R()");
    assert_eq!(check(&idle)["status"], "open", "{idle}");
}

#[test]
fn a_written_disjunction_stays_under_its_support() {
    let source = "predicate P() predicate Q() predicate R()
        spec t { (P() implies (P() or Q())) and (R() implies (P() or Q())) }
        proof t {
            assume P()
            assume R()
            P() or Q() by P()
            close }";
    let r = check(source);
    assert_eq!(r["status"], "open", "{r}");
    let facts = r["scope"]["tree"]["facts"].as_array().unwrap();
    assert_eq!(facts.len(), 3);
    assert_eq!(facts[2]["scope"], 1);
    assert_eq!(facts[2]["support"], json!([0]));
}
