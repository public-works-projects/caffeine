#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::{Value, json};

const NONE: &str = include_str!("../../examples/steps/twice-unoffered.open.caf");
const TWICE: &str = include_str!("../../examples/steps/twice.caf");
const BASE: &str = "predicate P() predicate Q()
postulate spec px { P() }
postulate spec fin { P() implies Q() }
spec trial { Q() }
proof trial {
";

fn check(source: &str, at: usize) -> Value {
    serde_json::from_str(&check_source(source, at)).unwrap()
}

fn find(source: &str, events: &[&str]) -> Value {
    let mut calls = 0;
    let raw = suggest_steps_source(source, |_| {
        calls += 1;
        Ok(Observation {
            output: "unsat\n".into(),
            events: events.iter().map(|e| e.to_string()).collect(),
            ..Default::default()
        })
    });
    assert_eq!(calls, 1);
    serde_json::from_str(&raw).unwrap()
}

#[test]
fn no_implicit_general_or_ground_rules_even_with_spurious_requests() {
    for (source, omitted) in [
        (NONE.to_owned(), json!(["step"])),
        (format!("{BASE}close }}"), json!(["px", "fin"])),
    ] {
        let r = find(&source, &["requested (r0 v0)", "requested (r0 (s1 v0))"]);
        let page = &r["cases"][0];
        assert_eq!(page["not_offered"], omitted);
        assert_eq!(page["allows"], json!([]));
        assert!(page["unused_allows"].is_null());
        assert!(!page["smt"].as_str().unwrap().contains("forall"));
        assert!(!page["query"].as_str().unwrap().contains("postulate"));
        assert!(r["error"].as_str().unwrap().contains("Not offered"));
        assert!(r["proposal"].is_null());
    }
}

#[test]
fn settings_never_supply_proof_facts_or_restrict_explicit_citations() {
    let open = format!("{BASE}allow px, fin\nclose }}");
    assert_eq!(check(&open, 0)["status"], "open");
    let explicit = open.replace("allow px, fin", "allow px(), fin()");
    assert_eq!(check(&explicit, 0)["status"], "open");
    assert_eq!(find(&explicit, &[])["lines"], find(&open, &[])["lines"]);
    assert_eq!(find(&open, &[])["cases"][0]["unused_allows"], json!([]));
    for setting in ["", "allow fin", "allow unknown"] {
        let source = TWICE.replace("allow step", setting);
        assert_eq!(check(&source, 0)["checked"], true);
    }
    for bad in [
        "allow",
        "allow px,",
        "allow px fin",
        "allow px, fin(a)",
        ". px",
    ] {
        let source = format!("{BASE}{bad}\nclose }}");
        assert_eq!(check(&source, 0)["status"], "invalid", "{source}");
    }
}

#[test]
fn cursor_groups_are_atomic_and_reset_is_local_to_the_proof() {
    let source = format!(
        "{BASE}allow px, fin\nP() by px()\n.\nallow fin\nQ() by fin()\nclose }}
spec next {{ P() }} proof next {{ close }}"
    );
    let at = |i| check(&source, i)["scope"]["allows"].clone();
    let start = source.find("allow").unwrap();
    let end = start + "allow px, fin".len();
    let dot = source.find('.').unwrap();
    assert_eq!(at(end - 1), json!([]));
    let span = json!({"start":start,"end":end});
    assert_eq!(
        at(end),
        json!([{"name":"px","span":span},{"name":"fin","span":span}])
    );
    assert_eq!(at(dot), at(end));
    assert_eq!(at(dot + 1), json!([]));
    assert_eq!(at(source.find("close").unwrap())[0]["name"], "fin");
    assert_eq!(at(source.rfind("close").unwrap()), json!([]));
}

#[test]
fn reset_retains_written_instances_and_local_implications() {
    let source = format!("{BASE}allow fin\nP() implies Q() by fin()\n.\nallow px\nclose }}");
    let r = find(&source, &[]);
    assert_eq!(r["lines"][0]["reason"], "by px");
    assert_eq!(r["lines"][1]["reason"], "by P");
    assert_eq!(r["cases"][0]["not_offered"], json!(["fin"]));
    assert_eq!(r["cases"][0]["unused_allows"], json!([]));
}

#[test]
fn unused_counts_only_selected_applications_in_the_final_edit() {
    let source = format!("{BASE}allow px, fin, px\nP() by px()\nclose }}").replace('\n', "\r\n");
    let r = find(&source, &[]);
    assert_eq!(r["lines"][0]["text"], "P implies Q by fin");
    assert_eq!(r["lines"][1]["text"], "Q by P");
    assert_eq!(
        r["cases"][0]["unused_allows"],
        json!([{"line":6,"name":"px"},{"line":6,"name":"px"}])
    );
    let source = NONE
        .replace(
            "spec twice",
            "postulate spec skip(x:A) { P(x) }\nspec twice",
        )
        .replace("close", "allow skip, step\nclose");
    let r = find(
        &source,
        &[
            "requested (r1 v0)",
            "requested (r0 v0)",
            "requested (r0 (s1 v0))",
        ],
    );
    assert_eq!(
        r["cases"][0]["unused_allows"],
        json!([{"line":11,"name":"skip"}])
    );
}

#[test]
fn bad_offers_and_solver_failures_get_distinct_diagnostics() {
    for name in ["trial", "unknown", "later"] {
        let source = format!("{BASE}allow {name}\nclose }} postulate spec later {{ Q() }}");
        let r: Value = serde_json::from_str(&suggest_steps_source(&source, |_| panic!())).unwrap();
        assert!(r["error"].as_str().unwrap().contains(name));
        let checked = check(&source, 0);
        assert_eq!(r["cases"], json!([]));
        assert_eq!(r["can_suggest"], false);
        assert_eq!(checked["can_suggest"], false);
        assert_eq!(checked["offer_error"], r["offer_error"]);
        assert_eq!(checked["offer_error"]["span"]["start"], BASE.len());
        assert_eq!(checked["status"], "open");
        assert_eq!(r["solver_failed"], false);
        let reset = source.replace("close", ".\nclose");
        assert_eq!(find(&reset, &[])["can_suggest"], true);
    }
    let r: Value =
        serde_json::from_str(&suggest_steps_source(NONE, |_| Err("offline".into()))).unwrap();
    assert_eq!(r["error"], "offline");
    assert_eq!(r["solver_failed"], true);
    assert!(r["cases"][0]["unused_allows"].is_null());
}
