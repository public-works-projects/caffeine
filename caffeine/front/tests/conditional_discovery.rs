//! R-TERM-04 TERM-SPLIT. Search is advisory and each arm has its own context.
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::{Value, json};

fn suggest(source: &str, solve: impl FnMut(String) -> Result<Observation, String>) -> Value {
    serde_json::from_str(&suggest_source(source, solve)).unwrap()
}

fn observed(events: &[&str]) -> Observation {
    Observation {
        output: "unsat\n".into(),
        assertions: vec!["[]".into(); 3],
        events: events.iter().map(|event| (*event).into()).collect(),
        ..Observation::default()
    }
}

fn checked(source: &str) {
    let reply: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(reply["checked"], true, "{source}\n{reply}");
}

const PREFIX: &str = "sort A
constant a: A
predicate P(A)
predicate Q(A)
predicate R(A)
spec seed(x: A) { P(x) }
postulate seed
spec positive(x: A) { (P(x) and Q(x)) implies R(x) }
postulate positive
spec negative(x: A) { (P(x) and not Q(x)) implies R(x) }
postulate negative
spec demo() { R(a) }
proof demo {
    allow seed
    close P(a)
    .
    if Q(a) {
        allow positive
        close R(a)
        close
    } else {
        allow negative
        close R(a)
        close
    }
}";

#[test]
fn discovery_repairs_the_shared_prefix_before_both_arm_local_checks() {
    let mut calls = 0;
    let reply = suggest(PREFIX, |query| {
        let rule = ["seed", "positive", "negative"][calls];
        for candidate in ["seed", "positive", "negative"] {
            assert_eq!(
                query.contains(&format!(":qid {candidate}")),
                candidate == rule,
                "{query}"
            );
        }
        assert_eq!(query.contains("(assert (P a))"), calls != 0, "{query}");
        assert_eq!(query.contains("(assert (Q a))"), calls == 1, "{query}");
        assert_eq!(
            query.contains("(assert (not (Q a)))"),
            calls == 2,
            "{query}"
        );
        calls += 1;
        Ok(observed(&[&format!("requested ({rule} a)")]))
    });
    assert_eq!(calls, 3, "{reply}");
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(reply["checked"], false);
    let pages = reply["cases"].as_array().unwrap();
    assert_eq!(pages.len(), 3);
    for (i, page) in pages.iter().enumerate() {
        assert_eq!(page["name"], ["Direct", "if", "else"][i]);
        assert_eq!(page["check_index"], 0);
        assert_eq!(page["checked"], false);
        assert_eq!(page["preview_effects"].as_array().unwrap().len(), 2);
        let start = page["source_range"]["start"].as_u64().unwrap() as usize;
        let end = page["source_range"]["end"].as_u64().unwrap() as usize;
        assert_eq!(
            &PREFIX[start..end],
            if i == 0 { "close P(a)" } else { "close R(a)" }
        );
    }
    assert_eq!(pages[0]["dependencies"], json!([]));
    for (page, arm) in pages[1..].iter().zip(["if", "else"]) {
        assert_eq!(page["dependencies"], json!(["demo"]));
        let origins = page["origins"].as_array().unwrap();
        assert!(
            origins.contains(&json!("Shared checked statement 1")),
            "{page}"
        );
        assert!(
            origins.contains(&json!(format!("Branch guard · {arm}"))),
            "{page}"
        );
    }
    checked(reply["proposal"].as_str().unwrap());
}

#[test]
fn unsuccessful_prefix_search_does_not_run_a_child_or_import_its_permissions() {
    let mut calls = 0;
    let reply = suggest(PREFIX, |query| {
        calls += 1;
        assert!(!query.contains("(Q a)"), "{query}");
        assert!(!query.contains(":qid positive"), "{query}");
        assert!(!query.contains(":qid negative"), "{query}");
        Ok(observed(&["requested (positive a)"]))
    });
    assert_eq!(calls, 1, "{reply}");
    assert_eq!(reply["cases"].as_array().unwrap().len(), 1);
    assert_eq!(reply["cases"][0]["check_index"], 0);
    assert!(reply["proposal"].is_null());
}

#[test]
fn arms_closed_by_a_repaired_prefix_do_not_mark_the_submission_checked() {
    let source = "sort A
constant a: A
predicate P(A)
predicate R(A)
spec seed(x: A) { R(x) }
postulate seed
spec demo { R(a) }
proof demo {
    allow seed
    close R(a)
    if P(a) { close } else { close }
}";
    let mut calls = 0;
    let reply = suggest(source, |_| {
        calls += 1;
        Ok(observed(&["requested (seed a)"]))
    });
    assert_eq!(calls, 1, "{reply}");
    assert_eq!(reply["checked"], false);
    let pages = reply["cases"].as_array().unwrap();
    assert_eq!(pages.len(), 3, "{pages:?}");
    for (page, arm) in pages[1..].iter().zip(["if", "else"]) {
        assert_eq!(page["name"], arm);
        assert_eq!(page["checked"], false);
        assert_eq!(page["dependencies"], json!(["demo"]));
        assert_eq!(page["solver"], "");
    }
    checked(reply["proposal"].as_str().unwrap());
}

#[test]
fn discovery_materializes_the_implicit_else_under_the_existing_outer_close() {
    let source = "sort A
predicate P(A)
predicate Q(A)
spec positive(x: A) { P(x) implies Q(x) }
postulate positive
spec negative(x: A) { not P(x) implies Q(x) }
postulate negative
spec demo(x: A) { Q(x) }
proof demo {
    allow negative
    if P(x) {
        use positive(x)
        close
    }
    close
}";
    let mut calls = 0;
    let reply = suggest(source, |query| {
        calls += 1;
        assert!(query.contains("(assert (not (P x)))"), "{query}");
        assert!(query.contains(":qid negative"), "{query}");
        Ok(observed(&["requested (negative x)"]))
    });
    assert_eq!(calls, 1, "{reply}");
    assert_eq!(reply["checked"], false);
    let pages = reply["cases"].as_array().unwrap();
    assert_eq!(pages.len(), 2, "{pages:?}");
    assert_eq!(pages[1]["name"], "else");
    assert!(pages[1]["check_index"].is_null());
    let range = &pages[1]["source_range"];
    assert!(range["start"].is_number());
    assert_eq!(range["start"], range["end"]);
    assert_eq!(pages[1]["lines"], json!(["use negative(x)"]));
    let proposal = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{reply}"));
    let body = proposal
        .split_once("else {")
        .unwrap()
        .1
        .split_once('}')
        .unwrap()
        .0;
    assert_eq!(body.trim(), "use negative(x)", "{proposal}");
    assert_eq!(
        proposal
            .lines()
            .filter(|line| line.trim() == "close")
            .count(),
        2
    );
    checked(proposal);
}

#[test]
fn a_shared_witness_reaches_each_query_without_leaking_an_arm_witness() {
    let source = "sort A
predicate P(A)
predicate Q(A)
predicate Done()
spec choose { exists z: A. P(z) }
postulate choose
spec positive(x: A) { (P(x) and Q(x)) implies Done }
postulate positive
spec negative(x: A) { (P(x) and not Q(x)) implies Done }
postulate negative
spec demo { Done }
proof demo {
    use choose with shared
    if Q(shared) {
        use choose with local
        allow positive
        close
    } else {
        allow negative
        close
    }
}";
    let mut calls = 0;
    let reply = suggest(source, |query| {
        assert!(query.contains("(declare-const shared A)"), "{query}");
        assert!(query.contains("(assert (or false (P shared)))"), "{query}");
        assert_eq!(
            query.contains("(declare-const local A)"),
            calls == 0,
            "{query}"
        );
        let rule = ["positive", "negative"][calls];
        calls += 1;
        Ok(observed(&[&format!("requested ({rule} shared)")]))
    });
    assert_eq!(calls, 2, "{reply}");
    assert_eq!(reply["checked"], false);
    let proposal = reply["proposal"].as_str().unwrap();
    assert!(proposal.contains("use positive(shared)"));
    assert!(proposal.contains("use negative(shared)"));
    checked(proposal);
}
