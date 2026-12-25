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
fn goals_true_by_form_need_neither_a_line_nor_an_opening() {
    for goal in [
        "(P() and P()) or not P()",
        "P() implies (P() or P())",
        "(P() or P()) implies (P() and P())",
    ] {
        assert_eq!(check(goal, "")["status"], "checked");
        let r = check(goal, "P() or not P() by lem(P())");
        assert_eq!(r["checked"], true, "{r}");
        assert_eq!(r["scope"]["tree"]["scopes"].as_array().unwrap().len(), 1);
    }
    assert_eq!(
        check(
            "(P() and (P() or Q())) or not P()",
            "P() or not P() by lem(P())"
        )["status"],
        "checked"
    );
}

#[test]
fn no_opening_from_a_written_identity_unless_it_is_the_goal() {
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
    // A goal is different: assuming its supposition states a row.
    for goal in [
        "P() implies (P() and P())",
        "P() implies P()",
        "P() iff P()",
    ] {
        let r = check(goal, "assume P()");
        assert_eq!(r["checked"], true, "{r}");
        assert_eq!(r["scope"]["tree"]["facts"][0]["formula"], "P");
    }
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
        let id = facts.iter().find(|f| f["reason"] == "id").unwrap();
        assert!(id["folded_into"].is_null());
        let opened: Vec<_> = facts
            .iter()
            .filter(|f| f["reason_kind"] == "opened")
            .map(|f| f["formula"].clone())
            .collect();
        assert_eq!(json!(opened), json!(["Q"]));
    }
    let r = check("P() implies P()", "P() implies Q() by pq()\nassume P()");
    assert_eq!(r["checked"], true, "{r}");
    // Here the assumption opens the goal as well as the row.
    assert_eq!(r["scope"]["tree"]["goals"][0]["scope"], 1);
}

#[test]
fn a_reason_true_by_form_can_state_itself_without_a_prior_row() {
    for goal in [
        "P() implies P()",
        "P() iff P()",
        "not (P() and not P())",
        "(P() or not P()) and (Q() or not Q())",
        "not ((P() and Q()) and not P())",
    ] {
        let doc = check(goal, &format!("{goal} by {goal}"));
        assert_eq!(doc["checked"], true, "{doc}");
        let row = &doc["scope"]["tree"]["facts"][0];
        assert_eq!(row["reading"], "wide");
        assert_eq!(row["sources"], json!([]));
    }
    for goal in ["P() iff Q()", "not (P() and not Q())", "P() or not Q()"] {
        let doc = check(goal, &format!("{goal} by {goal}"));
        assert_eq!(doc["status"], "open", "{doc}");
    }
}

#[test]
fn shorthand_and_expanded_reasons_share_the_same_checked_line() {
    for pivot in ["P()", "(P() or Q())", "(P() iff Q())", "(P() and Q())"] {
        let split = format!("{pivot} or not {pivot}");
        let mut reference = None;
        for reason in [
            format!("lem({pivot})"),
            format!("lnc({pivot})"),
            split.clone(),
            format!("not ({pivot} and not {pivot})"),
        ] {
            let doc = check(&split, &format!("{split} by {reason}"));
            assert_eq!(doc["checked"], true, "{doc}");
            let mut fact = doc["scope"]["tree"]["facts"][0].clone();
            fact.as_object_mut().unwrap().remove("span");
            fact.as_object_mut().unwrap().remove("reason_span");
            assert_eq!(&fact, reference.get_or_insert_with(|| fact.clone()));
        }
    }
    for reason in ["lnc(Missing())", "lem(Missing())", "lnc(P(), Q())"] {
        assert_eq!(
            check("P()", &format!("P() by {reason}"))["status"],
            "invalid"
        );
    }
}

#[test]
fn an_identity_never_cites_an_opening_as_its_own_proof() {
    for reason in [
        "lem(P())",
        "lnc(P())",
        "P() or not P()",
        "not (P() and not P())",
    ] {
        let doc = check(
            "P() or not P()",
            &format!("P() implies Q() by pq()\nassume P()\nP() or not P() by {reason}"),
        );
        assert_eq!(doc["checked"], true, "{doc}");
        let row = doc["scope"]["tree"]["facts"]
            .as_array()
            .unwrap()
            .last()
            .unwrap();
        assert_eq!(row["sources"], json!([]));
        assert_eq!(row["discharged"], json!([]));
    }
}
