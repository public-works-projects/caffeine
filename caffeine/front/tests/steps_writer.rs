#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::{Value, json};

const OPEN: &str = include_str!("../../examples/steps/twice.open.caf");
const TWICE: &str = include_str!("../../examples/steps/twice.caf");
const BOTH: &str = include_str!("../../examples/steps/both.caf");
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

const FIRST: &str = "requested (r0 v0)";
const NEXT: &str = "requested (r0 (s1 v0))";

fn run(source: &str, events: &[&str]) -> Value {
    let raw = suggest_steps_source(source, |query| {
        assert!(query.starts_with("; caffeine-close\n"));
        Ok(Observation {
            output: "unsat\n(:rlimit-count 80)".into(),
            events: events.iter().map(|e| e.to_string()).collect(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(reply["checked"], false);
    if let Some(proposal) = reply["proposal"].as_str() {
        let edit = &reply["edit"];
        assert_eq!(edit["start"], edit["end"]);
        let mut edited = source.to_string();
        edited.insert_str(
            edit["start"].as_u64().unwrap() as usize,
            edit["text"].as_str().unwrap(),
        );
        assert_eq!(edited, proposal);
        let replay: Value = serde_json::from_str(&check_source(proposal, 0)).unwrap();
        assert_eq!(replay["checked"], true, "{reply}");
    } else {
        assert!(reply["edit"].is_null());
        assert_eq!(reply["lines"], json!([]));
        assert_eq!(reply["trace"]["edits"], json!([]));
    }
    reply
}

#[test]
fn orders_and_slices_instances_without_moving_the_observations() {
    let reply = run(OPEN, &[NEXT, FIRST, FIRST, "requested (r0 (s1 (s1 v0)))"]);
    assert_eq!(reply["proposal"], twice());
    assert_eq!(reply["status"], "open");
    assert_eq!(
        reply["diagnostic"]["span"]["start"],
        OPEN.find("close").unwrap()
    );
    let case = &reply["cases"][0];
    assert_eq!(case["events"][0], NEXT);
    assert_eq!(case["observations"][0], "Requested · step(f(a))");
    assert_eq!(case["theorem"], "twice");
    let lines = &reply["lines"];
    assert_eq!(
        lines[0]["observed"],
        json!({"rule":"step","arguments":["a"],"event":1})
    );
    assert_eq!(lines[1]["observed"]["event"], 0);
    assert_eq!(lines[2]["constructed"]["premises"], json!(["P(f(a))"]));
    let steps = reply["trace"]["steps"].as_array().unwrap();
    let solver = steps.iter().find(|s| s["kind"] == "solver").unwrap();
    assert_eq!(solver["cost"]["work"]["rlimit_count"], 80);
    assert_eq!(steps.last().unwrap()["outcome"], "checked");
    assert_eq!(
        reply["trace"]["edits"][0]["lines"]
            .as_array()
            .unwrap()
            .len(),
        3
    );
}

#[test]
fn insufficient_or_malformed_events_never_supply_a_proposal_even_with_unsat() {
    for fake in [
        "queued (r0 v0)",
        "satisfied (r0 v0)",
        "requested (r0 s0)",
        "requested (r0 v0 v0)",
        "requested (r0 v00)",
        "requested (r1 v0)",
        "requested (r0 (s1))",
        "requested (r0 (s1 s0))",
        "requested (r0 v0) close",
        "requested (r0 (s0 v0))",
    ] {
        let reply = run(OPEN, &[NEXT, fake]);
        assert!(reply["proposal"].is_null(), "{fake}");
        assert_eq!(reply["solver_failed"], false);
    }
}

#[test]
fn a_constant_that_z3_made_up_becomes_a_term_of_its_sort() {
    let reply = run(OPEN, &[NEXT, "requested (r0 skolem!0)"]);
    assert_eq!(reply["proposal"], twice());
    assert_eq!(reply["lines"][0]["observed"]["arguments"], json!(["a"]));
}

#[test]
fn a_spec_below_that_nobody_proved_does_not_hold_the_edit_back() {
    let source = format!("{OPEN}\nspec another(a:A) {{ P(a) }}");
    let raw = suggest_steps_source(&source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            events: vec![FIRST.into(), NEXT.into()],
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    let judged = check_source(reply["proposal"].as_str().unwrap(), 0);
    let judged: Value = serde_json::from_str(&judged).unwrap();
    assert_eq!(judged["proofs"][0]["checked"], true);
    assert_eq!(judged["status"], "open");
}

#[test]
fn solver_failure_is_separate_and_invalid_or_complete_text_skips_discovery() {
    let failed: Value =
        serde_json::from_str(&suggest_steps_source(OPEN, |_| Err("stopped".into()))).unwrap();
    assert_eq!(failed["solver_failed"], true);
    assert_eq!(failed["error"], "stopped");
    assert!(failed["proposal"].is_null());
    for source in [
        TWICE,
        "?",
        &OPEN.replace("close", "P(f(f(a))) by step(f(a))\nclose"),
    ] {
        let reply: Value = serde_json::from_str(&suggest_steps_source(source, |_| {
            panic!("unexpected solver call")
        }))
        .unwrap();
        assert_eq!(reply["cases"], json!([]));
        assert!(reply["proposal"].is_null());
    }
}

#[test]
fn keeps_unicode_crlf_comments_and_completes_a_partial_proof() {
    let prefix = OPEN
        .replace("close", "P(f(a)) by step(a) // café\n    close")
        .replace("step", "β")
        .replace('\n', "\r\n");
    let reply = run(&prefix, &[NEXT]);
    assert_eq!(
        reply["edit"]["text"],
        "P(f(a)) implies P(f(f(a))) by β(f(a))\r\n\r\n    P(f(f(a))) by P(f(a))\r\n    "
    );
    assert_eq!(reply["edit"]["start"], prefix.find("close").unwrap());
    assert_eq!(reply["diagnostic"]["column"], 5);
}

#[test]
fn supplies_missing_framing_without_attributing_it_to_solver() {
    let (pre, _) = OPEN.split_once("proof twice").unwrap();
    for body in [
        "{}",
        "{ close }",
        "{ assume P(a) }",
        "{ assume P(a)}",
        "{\n}",
    ] {
        let body = body.replacen('{', "{ allow step\n", 1);
        let source = format!("{pre}proof twice {body}");
        let reply = run(&source, &[FIRST, NEXT]);
        assert!(reply["proposal"].is_string(), "{reply}");
        for line in reply["lines"].as_array().unwrap() {
            if line["constructed"]["kind"] != "application" {
                assert!(line["observed"].is_null());
            }
        }
    }
}

#[test]
fn multi_condition_schedules_supply_first_and_can_keep_a_suffix() {
    let (pre, _) = BOTH.split_once("proof trial").unwrap();
    let source = format!("{pre}proof trial {{ allow both, supply\nassume P(a)\nclose }}");
    let reply = run(&source, &[FIRST, "requested (r1 v0)"]);
    assert_eq!(
        reply["cases"][0]["lines"],
        json!([
            "Q(a) by supply(a)",
            "P(a) implies (Q(a) implies R(a)) by both(a)",
            "R(a) by P(a) and Q(a)"
        ])
    );
    assert_eq!(
        reply["lines"][2]["constructed"]["premises"],
        json!(["P(a)", "Q(a)"])
    );
    let partial = source.replace("implies R(a)", "implies (Q(a) implies R(a))");
    let reply = run(&partial, &[FIRST]);
    assert_eq!(
        reply["lines"][0]["text"],
        "P(a) implies (Q(a) implies R(a)) by both(a)"
    );
}

#[test]
fn local_implication_and_parameterless_rules_need_no_invented_request() {
    let source = "sort T predicate A() predicate B(T) postulate spec a { A() }
        postulate spec ab(x:T) { A() implies B(x) }
        spec b(t:T) { B(t) } proof b { allow a\nA() implies B(t) by ab(t)\nclose }";
    let reply = run(source, &[]);
    assert_eq!(reply["cases"][0]["lines"], json!(["A by a", "B(t) by A"]));
    assert_eq!(reply["lines"][0]["constructed"]["kind"], "ground_rule");
    assert_eq!(reply["lines"][1]["constructed"]["kind"], "local");
    assert!(reply["lines"][1]["observed"].is_null());
}

#[test]
fn only_earlier_admissions_are_available_and_cyclic_requests_stall() {
    let source = "sort T predicate A(T) predicate B(T) predicate C(T)
      postulate spec first(x:T) { A(x) implies B(x) }
      spec lemma(x:T) { A(x) implies B(x) }
      proof lemma { assume A(x)
        B(x) by first(x)
        close }
      spec trial(t:T) { A(t) implies B(t) }
      proof trial { allow first, lemma\nclose }
      postulate spec late(x:T) { B(x) }";
    let reply = run(source, &["requested (r1 v0)"]);
    assert_eq!(
        reply["cases"][0]["lines"],
        json!(["A(t) implies B(t) by lemma(t)"])
    );
    assert!(run(source, &["requested (r2 v0)"])["proposal"].is_null());
    let cycle = "sort T predicate A(T) predicate B(T)
      postulate spec ab(x:T) { A(x) implies B(x) }
      postulate spec ba(x:T) { B(x) implies A(x) }
      spec trial(t:T) { A(t) } proof trial { allow ab, ba\nclose }";
    assert!(run(cycle, &[FIRST, "requested (r1 v0)"])["proposal"].is_null());
}

#[test]
fn grouped_conjunctions_keep_projections_and_whole_citations() {
    let decl = "predicate P() predicate Q() predicate R() predicate S() predicate T()";
    for (rules, offers, goal, expected) in [
        (
            "postulate spec seed { (P() and Q()) and R() } postulate spec finish { P() implies T() }",
            "seed, finish",
            "T()",
            "T by P",
        ),
        (
            "postulate spec seed { ((P() and Q()) and R()) or S() }",
            "seed",
            "(P() and (Q() and R())) or S()",
            "(P and Q and R) or S by seed",
        ),
    ] {
        let source =
            format!("{decl} {rules} spec t {{ {goal} }} proof t {{ allow {offers}\nclose }}");
        let reply = run(&source, &[]);
        assert!(
            reply["proposal"]
                .as_str()
                .unwrap_or_default()
                .contains(expected),
            "{reply}"
        );
    }
}
