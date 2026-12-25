#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::{Value, json};

const OPEN: &str = include_str!("../../examples/steps/twice.open.caf");
const CLOSED: &str = include_str!("../../examples/steps/twice.caf");

// The finder states the rules it uses, then argues from them. The example
// file cites the rule at each step.
fn twice() -> String {
    let (before, _) = OPEN.split_once("    close").unwrap();
    format!(
        "{before}    P(a) implies P(f(a)) by step(a)
    P(f(a)) implies P(f(f(a))) by step(f(a))

    P(f(f(a))) by P(f(a))
    close
}}
"
    )
}

fn suggest(source: &str, events: &[&str]) -> Value {
    let mut sent = None;
    let raw = suggest_steps_source(source, |script| {
        sent.get_or_insert(script);
        Ok(Observation {
            output: "unsat".into(),
            events: events.iter().map(|e| e.to_string()).collect(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(reply["can_suggest"], sent.is_some());
    if let Some(script) = sent {
        let page = &reply["cases"][0];
        assert_eq!(page["smt"], script);
        let count = |op: &str| script.lines().filter(|line| line.starts_with(op)).count();
        for key in ["origins", "origin_spans"] {
            assert_eq!(page[key].as_array().unwrap().len(), count("(assert "));
        }
        assert_eq!(
            page["declaration_origins"].as_array().unwrap().len(),
            count("(declare-")
        );
    }
    reply
}

fn slices<'a>(source: &'a str, page: &Value) -> Vec<&'a str> {
    page["origin_spans"]
        .as_array()
        .unwrap()
        .iter()
        .map(|span| {
            let index = |key: &str| span[key].as_u64().unwrap() as usize;
            &source[index("start")..index("end")]
        })
        .collect()
}

#[test]
fn eligibility_predicts_dispatch_independently_of_cursor_or_success() {
    for (source, expected) in [
        (OPEN, true),
        (&OPEN.replace("    close", ""), true),
        (&OPEN.replace("assume P(a)", ""), true),
        (CLOSED, false),
        ("?", false),
        ("spec x { }", false),
        ("predicate P() spec x { P() }", false),
        (
            &OPEN.replace("close", "P(f(f(a))) by step(f(a))\nclose"),
            false,
        ),
        (&OPEN.replace("close", "close // } in a comment"), true),
        (&OPEN.replace("close", "close\nclose"), false),
        (&OPEN.replace("close\n}", "close // }"), false),
        (OPEN.trim_end_matches(['\n', '}']), false),
    ] {
        let reply = suggest(source, &[]);
        assert_eq!(reply["can_suggest"], expected, "{source}");
        assert!(reply["proposal"].is_null());
        for offset in [0, source.len()] {
            let checked: Value = serde_json::from_str(&check_source(source, offset)).unwrap();
            assert_eq!(checked["can_suggest"], expected, "{source}");
        }
    }
}

#[test]
fn displays_the_obligation_and_reasons_before_any_proposal_is_applied() {
    let reply = suggest(OPEN, &["requested (r0 v0)", "requested (r0 (s1 v0))"]);
    assert_eq!(reply["proposal"], twice());
    let page = &reply["cases"][0];
    assert_eq!(
        slices(OPEN, page),
        ["P(x) implies P(f(x))", "assume P(a)", "P(f(f(a)))"]
    );
    assert_eq!(
        page["origins"],
        json!([
            "Postulate step",
            "Assumption · P(a)",
            "Denied goal of twice · P(f(f(a)))"
        ])
    );
    let query = page["query"].as_str().unwrap();
    assert!(query.contains("postulate spec step(x: A)"));
    assert!(query.contains("assume P(a)"));
    assert!(query.contains("denial of P(f(f(a)))"));
    assert!(!query.contains("by step"));
    assert_eq!(reply["lines"][1]["reason"], "by step(f(a))");
}

#[test]
fn implicit_condition_and_nested_goal_keep_exact_utf8_ranges_even_on_solver_failure() {
    let source = "sort T predicate α(T) predicate β(T)
        spec trial(x:T) { α( x ) // α implies β
          implies (β(x) implies α(x)) } proof trial {}";
    let reply: Value =
        serde_json::from_str(&suggest_steps_source(source, |_| Err("stopped".into()))).unwrap();
    assert_eq!(reply["solver_failed"], true);
    let page = &reply["cases"][0];
    assert_eq!(slices(source, page), ["α( x )", "(β(x) implies α(x))"]);
    assert_eq!(page["origins"][0], "Outer condition of trial");
    assert!(page["query"].as_str().unwrap().contains("assume α(x)"));
}

#[test]
fn maps_duplicate_facts_and_distinguishes_prior_proofs_from_separate_postulates() {
    let source = "predicate assumed() predicate B()
        spec ax { assumed() } postulate ax
        spec lemma { assumed() } proof lemma { assumed() by ax()
            close }
        spec trial { B() } proof trial {
            allow ax, lemma
            assumed() by ax()
            assumed() by lemma()
            close }";
    let reply = suggest(source, &[]);
    let page = &reply["cases"][0];
    assert_eq!(
        slices(source, page),
        [
            "assumed()",
            "assumed()",
            "assumed() by ax()",
            "assumed() by lemma()",
            "B()"
        ]
    );
    assert_eq!(page["origins"][0], "Postulate ax");
    assert_eq!(page["origins"][1], "Proved spec lemma");
    assert_eq!(page["origins"][2], "Checked fact · assumed");
    let query = page["query"].as_str().unwrap();
    assert!(!query.contains("postulate spec lemma"));
    assert!(query.contains("postulate spec ax"));
}

#[test]
fn bare_and_legacy_calls_send_identical_smt_and_replay_the_same_edit() {
    let legacy = "sort T
function home() -> T
predicate Ready()
predicate P(T)
postulate spec seed() { Ready() }
postulate spec finish() { Ready() implies P(home()) }
spec trial() { P(home()) }
proof trial {
  allow finish
  Ready() by seed()
  close
}";
    let bare = legacy.replace("()", "");
    let expected = suggest(&bare, &[]);
    for source in [bare.as_str(), legacy] {
        let reply = suggest(source, &[]);
        let page = &reply["cases"][0];
        assert_eq!(page["smt"], expected["cases"][0]["smt"]);
        assert_eq!(page["query"], expected["cases"][0]["query"]);
        assert!(!page["query"].as_str().unwrap().contains("()"));
        let written_fact = source.lines().find(|s| s.starts_with("  Ready")).unwrap();
        assert!(slices(source, page).contains(&written_fact.trim_start()));
        assert_eq!(reply["lines"][0]["text"], "Ready implies P(home) by finish");
        assert_eq!(reply["lines"][1]["text"], "P(home) by Ready");
        let proposal = reply["proposal"].as_str().expect("checked proposal");
        let edit = &reply["edit"];
        let mut applied = source.to_owned();
        applied.insert_str(
            edit["start"].as_u64().unwrap() as usize,
            edit["text"].as_str().unwrap(),
        );
        assert_eq!(proposal, applied);
        let checked: Value = serde_json::from_str(&check_source(proposal, 0)).unwrap();
        assert_eq!(checked["checked"], true, "{checked}");
    }
}

#[test]
fn observed_nullary_function_argument_displays_bare() {
    let source = "sort T function home() -> T predicate P(T)
        postulate spec establish(x:T) { P(x) }
        spec trial { P(home()) } proof trial { allow establish\nclose }";
    let reply = suggest(source, &["requested (r0 s1)"]);
    let line = &reply["lines"][0];
    assert_eq!(line["observed"]["arguments"], json!(["home"]));
    assert_eq!(line["text"], "P(home) by establish(home)");
    let proposal = reply["proposal"].as_str().expect("checked proposal");
    let checked: Value = serde_json::from_str(&check_source(proposal, 0)).unwrap();
    assert_eq!(checked["checked"], true, "{checked}");
}

#[test]
fn reason_is_independent_of_observation_and_absent_on_framing() {
    let source = "sort T predicate P(T) predicate Q(T)
        postulate spec rule(x:T) { P(x) implies Q(x) }
        spec trial(x:T) { P(x) implies Q(x) } proof trial { allow rule\n}";
    let reply = suggest(source, &["requested (r0 v0)"]);
    assert_eq!(reply["lines"][0]["reason"], "by rule(x)");
    assert_eq!(reply["lines"][1]["text"], "close");
    assert_eq!(reply["lines"][1]["reason"], Value::Null);
    let local = source.replace(
        "trial { allow rule\n}",
        "trial { assume P(x)\nP(x) implies Q(x) by rule(x)\nclose }",
    );
    let reply = suggest(&local, &[]);
    assert_eq!(reply["checked"], true);
    assert_eq!(reply["lines"], json!([]));
    // An ordinary fact P is not an explicit opening.
    let local = local.replace(
        "spec trial(x:T) { P(x) implies Q(x) } proof trial { assume P(x)",
        "postulate spec p(x:T) { P(x) } spec trial(x:T) { Q(x) } proof trial { P(x) by p(x)",
    );
    let reply = suggest(&local, &[]);
    // `close` forces the goal from these rows, so nothing is suggested.
    assert_eq!(reply["checked"], true);
    assert_eq!(reply["lines"], json!([]));
}
