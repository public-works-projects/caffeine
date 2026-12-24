#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

fn check(goal: &str, lines: &str) -> Value {
    let src = format!(
        "predicate P() predicate Q() postulate spec pq {{ P() implies Q() }}
         postulate spec id {{ P() implies P() }}
         spec t {{ {goal} }} proof t {{ {lines}\nclose }}"
    );
    serde_json::from_str(&check_source(&src, src.rfind("close").unwrap())).unwrap()
}

#[test]
fn direct_excluded_middle_proves_contracted_goals_without_an_opening() {
    for goal in [
        "(P() and P()) or not P()",
        "P() implies (P() or P())",
        "(P() or P()) implies (P() and P())",
    ] {
        assert_eq!(check(goal, "")["status"], "open");
        let r = check(goal, "P() or not P() by lem(P())");
        assert_eq!(r["checked"], true, "{r}");
        assert_eq!(r["scope"]["tree"]["scopes"].as_array().unwrap().len(), 1);
    }
    assert_eq!(
        check(
            "(P() and (P() or Q())) or not P()",
            "P() or not P() by lem(P())"
        )["status"],
        "open"
    );
}

#[test]
fn no_opening_from_an_identity_in_any_written_form() {
    for line in [
        "P() implies P() by id()",
        "P() implies P() by lem(P())",
        "P() implies (P() and P()) by id()",
        "P() or not P() by lem(P())",
        "P() implies Q() implies (P() and Q()) by lem(P() and Q())",
    ] {
        let r = check("Q()", &format!("{line}\nassume P()"));
        assert_eq!(r["status"], "invalid", "{r}");
        assert!(
            r["error"]["message"]
                .as_str()
                .unwrap()
                .contains("cannot be opened"),
            "{r}"
        );
        assert_eq!(r["scope"]["tree"]["facts"].as_array().unwrap().len(), 1);
        assert_eq!(r["scope"]["tree"]["scopes"].as_array().unwrap().len(), 1);
    }
    let goal = "P() implies (P() and P())";
    assert_eq!(check(goal, "assume P()")["status"], "invalid");
    assert!(
        !check(goal, "")["error"]["message"]
            .as_str()
            .unwrap()
            .contains("assume")
    );
    assert_eq!(check("P() iff P()", "assume P()")["status"], "invalid");
    assert_eq!(
        check("P() iff P()", "P() or not P() by lem(P())")["checked"],
        true
    );
}

#[test]
fn a_real_opening_leaves_early_and_late_identities_alone() {
    for lines in [
        "P() implies P() by id()\nP() implies Q() by pq()\nassume P()",
        "P() implies Q() by pq()\nassume P()\nP() implies P() by id()",
    ] {
        let r = check("P() implies Q()", lines);
        assert_eq!(r["checked"], true, "{r}");
        let facts = r["scope"]["tree"]["facts"].as_array().unwrap();
        assert_eq!(facts.len(), 4);
        let id = facts.iter().find(|f| f["reason"] == "id()").unwrap();
        assert!(id["folded_into"].is_null());
        let opened: Vec<_> = facts
            .iter()
            .filter(|f| f["reason_kind"] == "opened")
            .map(|f| f["formula"].clone())
            .collect();
        assert_eq!(json!(opened), json!(["Q()"]));
    }
    let r = check("P() implies P()", "P() implies Q() by pq()\nassume P()");
    assert_eq!(r["checked"], true, "{r}");
    assert_eq!(r["scope"]["tree"]["goals"][0]["scope"], 0);
}
