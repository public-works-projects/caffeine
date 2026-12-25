#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use serde_json::{Value, json};

const OPEN: &str = include_str!("../../examples/steps/parts.open.caf");
const PARTS: &str = "    P(a) implies (Q(a) and R(a)) by pair(a)
    (P(a) and Q(a)) implies S(a) by finish(a)

    S(a) by P(a) and Q(a)
    close
}
";

fn run(src: &str, events: &[&str]) -> Value {
    let raw = suggest_steps_source(src, |_| {
        Ok(Observation {
            events: events.iter().map(|s| s.to_string()).collect(),
            output: "unsat\n(:rlimit-count 22)".into(),
            ..Default::default()
        })
    });
    let r: Value = serde_json::from_str(&raw).unwrap();
    if let Some(text) = r["proposal"].as_str() {
        let checked: Value = serde_json::from_str(&caffeine_steps::check_source(text, 0)).unwrap();
        assert_eq!(checked["checked"], true, "{r}");
        assert!(
            r["lines"]
                .as_array()
                .unwrap()
                .iter()
                .all(|l| l["constructed"]["kind"] != "structural")
        );
    }
    r
}

#[test]
fn one_observed_pair_can_supply_multiple_goals_and_an_alternative() {
    let r = run(OPEN, &["requested (r1 v0)", "requested (r0 v0)"]);
    let (before, _) = OPEN.split_once("    close").unwrap();
    assert_eq!(r["proposal"], format!("{before}{PARTS}"), "{r}");
    assert_eq!(r["lines"][0]["observed"]["event"], 1);
    assert_eq!(r["lines"][1]["observed"]["event"], 0);
    let smt = r["cases"][0]["smt"].as_str().unwrap();
    assert!(smt.contains("(not (and ") && smt.contains("(or "));
    let pair = "    Q(a) and R(a) by pair(a)\n";
    let partial = OPEN.replace("    close", &format!("{pair}    close"));
    let r = run(&partial, &["requested (r1 v0)"]);
    let page = &r["cases"][0];
    let (_, rest) = PARTS.split_once('\n').unwrap();
    assert_eq!(r["proposal"], format!("{before}{pair}{rest}"), "{r}");
    assert_eq!(page["facts"], json!(["P(a)", "Q(a)", "R(a)"]));
    assert_eq!(
        page["query"]
            .as_str()
            .unwrap()
            .matches("by pair(a)")
            .count(),
        1
    );
    assert_eq!(page["origin_spans"][3], page["origin_spans"][4]);
}

#[test]
fn uses_the_opening_and_closes_without_constructing_connective_lines() {
    let example = include_str!("../../examples/steps/either.caf");
    let open = example
        .replace("    assume P(a) and Q(a)\n", "")
        .replace("    close\n", "");
    let r = run(&open, &[]);
    assert_eq!(r["proposal"], example, "{r}");
    assert_eq!(
        r["cases"][0]["lines"],
        json!(["assume P(a) and Q(a)", "close"])
    );
    assert_eq!(r["cases"][0]["facts"], json!(["P(a)", "Q(a)"]));
}

#[test]
fn no_distribution_or_disjunction_elimination_even_with_unsat() {
    let src = "predicate P() predicate Q() predicate R()
        postulate spec given { P() or Q() }
        spec trial { R() and P() } proof trial { allow given\nclose }";
    for goal in ["P()", "R() or P()", "P() and Q()", "R() and P()"] {
        assert!(run(&src.replace("R() and P()", goal), &[])["proposal"].is_null());
    }
    let r = run(&src.replace("R() and P()", "Q() or P()"), &[]);
    assert_eq!(r["lines"][0]["text"], "Q or P by given");
    let r = run(&src.replace("R() and P()", "(P() or Q()) or R()"), &[]);
    assert_eq!(r["lines"][0]["text"], "P or Q by given");
}

#[test]
fn facts_from_a_pair_can_be_used_for_equality_and_local_implication() {
    let src = "sort A function a() -> A function b() -> A predicate P(A) predicate R()
        postulate spec bundle { (a() = b() and P(a())) and (P(b()) implies R()) }
        spec trial { R() and P(b()) } proof trial { allow bundle\nclose }";
    let r = run(src, &[]);
    assert_eq!(r["lines"][1]["text"], "P(b) by a = b", "{r}");
    assert_eq!(r["lines"][2]["text"], "R by P(b)");
}

#[test]
fn a_residual_target_consumes_the_first_conjunct_only() {
    let src = "predicate P() predicate Q() predicate R() predicate S()
        postulate spec rule { P() and Q() and R() implies S() }
        spec trial { P() implies (Q() and R() implies S()) }
        proof trial { allow rule\nassume P()
        close }";
    assert_eq!(
        run(src, &[])["lines"][0]["text"],
        "(P and Q and R) implies S by rule"
    );
}

#[test]
fn grouped_statement_spans_keep_only_the_relevant_side() {
    let src = "predicate P() predicate Q() predicate R()
        spec trial { (( (P() and Q()) implies (Q() and R()) )) }
        proof trial { close }";
    let r = run(src, &[]);
    let ranges = &r["cases"][0]["origin_spans"];
    let text = |i: usize| {
        &src[ranges[i]["start"].as_u64().unwrap() as usize
            ..ranges[i]["end"].as_u64().unwrap() as usize]
    };
    assert_eq!(text(0), "(P() and Q())");
    assert_eq!(text(1), "(Q() and R())");
}

#[test]
fn implication_parts_keep_whole_and_partially_applied_instances() {
    let base = "predicate P() predicate Q() predicate R() predicate S()
        postulate spec prior { P() implies Q() }
        postulate spec ready { R() }
        postulate spec grouped { R() and P() implies S() }";
    for goal in [
        "(P() implies Q()) and R()",
        "(P() implies Q()) or Q()",
        "R() and (P() implies S())",
        "(P() implies Q()) and (P() implies S())",
    ] {
        let r = run(
            &format!(
                "{base} spec trial {{ {goal} }} proof trial {{ allow prior, ready, grouped\nclose }}"
            ),
            &[],
        );
        assert!(r["proposal"].is_string(), "{goal} {r}");
    }
}
