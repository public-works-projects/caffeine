#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::{Value, json};

// The rows written so far already force the goal. No request is made.
fn closes(source: &str) {
    let raw = suggest_steps_source(source, |_| panic!("nothing is left to find"));
    let r: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(r["checked"], true, "{r}");
}

fn run(source: &str, events: &[&str]) -> Value {
    let mut calls = 0;
    let raw = suggest_steps_source(source, |_| {
        calls += 1;
        Ok(Observation {
            output: "unsat\n".into(),
            events: events.iter().map(|s| s.to_string()).collect(),
            ..Default::default()
        })
    });
    assert_eq!(calls, 1);
    let r: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(r["checked"], false);
    if let Some(proposal) = r["proposal"].as_str() {
        let checked: Value = serde_json::from_str(&check_source(proposal, 0)).unwrap();
        assert_eq!(checked["checked"], true, "{proposal}");
    }
    r
}

#[test]
fn reverse_needs_a_real_denial_and_an_offered_instance() {
    let source = "sort T predicate P(T) predicate Q(T)
        postulate spec pq(x:T) { P(x) implies Q(x) }
        spec reverse(a:T) { not Q(a) implies not P(a) }
        proof reverse { allow pq\nclose }";
    let events = ["requested (r0 v0)"];
    let reply = run(source, &events);
    // The rule turned round is the goal itself.
    assert_eq!(
        reply["cases"][0]["lines"],
        json!(["not Q(a) implies not P(a) by pq(a)"])
    );
    assert_eq!(reply["lines"][0]["observed"]["event"], 0);
    assert_eq!(reply["cases"][0]["unused_allows"], json!([]));
    assert!(run(source, &[])["proposal"].is_null());
    for bad in [
        source.replace("not Q(a)", "Q(a)"),
        source.replace("allow pq", ""),
    ] {
        assert!(run(&bad, &events)["proposal"].is_null());
    }
}

#[test]
fn clash_uses_both_rows_even_when_the_negative_is_derived() {
    let src = "predicate P() postulate spec yes { P() } postulate spec no { not P() }
        spec trial { false } proof trial { allow yes, no\nclose }";
    let r = run(src, &[]);
    assert_eq!(
        r["cases"][0]["lines"],
        json!(["not P by no", "P by yes", "false by lnc(P)"])
    );
    assert!(r["lines"][2]["observed"].is_null());
    for name in ["yes", "no"] {
        assert!(run(&src.replace("yes, no", name), &[])["proposal"].is_null());
    }
}

#[test]
fn rewrite_requires_the_equivalence_and_the_unchanged_context() {
    let src = "predicate P() predicate Q() predicate R()
        postulate spec pair { P() iff Q() }
        postulate spec either { P() or R() }
        spec trial { Q() or R() } proof trial { allow pair, either\nclose }";
    let r = run(src, &[]);
    assert_eq!(r["lines"][2]["text"], "Q or R by P iff Q");
    assert!(r["lines"][2]["observed"].is_null());
    assert_eq!(r["cases"][0]["unused_allows"], json!([]));
    let local = src.replace(
        "allow pair, either",
        "P() iff Q() by pair()\nP() or R() by either()",
    );
    closes(&local);
    for bad in [
        src.replace("pair, either", "either"),
        src.replace("Q() or R()", "Q() or P()"),
    ] {
        assert!(run(&bad, &[])["proposal"].is_null());
    }
}

#[test]
fn optional_rewrite_never_displaces_a_forward_proof_with_different_grouping() {
    let src = "predicate D() predicate P() predicate Q() predicate R() predicate S() predicate T()
        postulate spec finish { D() implies ((S() and T()) or R()) }
        postulate spec mismatch { (P() and (Q() and T())) or R() }
        postulate spec grouped { ((P() and Q()) and T()) or R() }
        postulate spec eq { (P() and Q()) iff S() }
        postulate spec seed { D() }
        spec trial { (S() and T()) or R() }
        proof trial { allow finish, mismatch, grouped, eq, seed\nclose }";
    let r = run(src, &[]);
    assert_eq!(r["lines"].as_array().unwrap().len(), 3, "{r}");
    assert_eq!(r["lines"][1]["reason"], "by finish");
    let bad = run(&src.replace(", seed\n", "\n"), &[]);
    // Without the seed the goal still follows, by cases.
    assert!(bad["proposal"].is_string(), "{bad}");
}

fn from_scratch(example: &str, offers: &str) -> String {
    let (start, rest) = example.split_once("proof ").unwrap();
    let (name, rest) = rest.split_once('{').unwrap();
    let (_, after) = rest.split_once('}').unwrap();
    format!("{start}proof {name}{{\n    allow {offers}\n    close\n}}{after}")
}

#[test]
fn each_arm_must_establish_its_own_input_even_for_a_shared_line() {
    let src = from_scratch(include_str!("../../examples/steps/branches.caf"), "finish");
    let events = ["requested (r0 v0)"];
    let r = run(&src, &events);
    assert_eq!(
        r["cases"][0]["lines"],
        json!([
            "P(a) implies R(a) by finish(a)",
            "Q(a) implies R(a) by finish(a)"
        ])
    );
    for i in 0..2 {
        assert_eq!(r["lines"][i]["observed"]["event"], 0);
    }
    for need in ["P(x)", "Q(x)", "(P(x) and Q(x))"] {
        let bad = src.replace("(P(x) or Q(x))", need);
        assert!(run(&bad, &events)["proposal"].is_null());
    }
}

#[test]
fn two_directions_require_separate_derivations() {
    let src = from_scratch(
        include_str!("../../examples/steps/iff.caf"),
        "forward, backward",
    );
    let r = run(&src, &[]);
    assert_eq!(
        r["cases"][0]["lines"],
        json!(["P implies Q by forward", "Q implies P by backward"])
    );
    for keep in ["forward", "backward"] {
        let bad = src.replace("forward, backward", keep);
        assert!(run(&bad, &[])["proposal"].is_null());
    }
}

#[test]
fn nested_goals_share_applications_only_after_both_paths_open() {
    let src = from_scratch(include_str!("../../examples/steps/chains.caf"), "px, fin");
    let events = ["requested (r0 v0)", "requested (r1 v0)"];
    let r = run(&src, &events);
    assert_eq!(
        r["cases"][0]["lines"],
        json!([
            "P(a) implies X(a) by px(a)",
            "(X(a) and Q(a)) implies R(a) by fin(a)",
            "assume P(a)",
            "assume Q(a)",
            "R(a) by X(a) and Q(a)"
        ])
    );
    assert!(run(&src, &events[..1])["proposal"].is_null());
    let bad = src.replace("Q(a) implies (P(a) implies R(a))", "Q(a) implies R(a)");
    assert!(run(&bad, &events)["proposal"].is_null());
}

#[test]
fn a_local_implication_supplies_the_negative_half_of_a_clash_at_close() {
    let src = "predicate P() predicate Q()
        postulate spec pq { P() implies not Q() }
        spec t { P() and Q() implies false }
        proof t { assume P() and Q()
        P() implies not Q() by pq()
        close }";
    closes(src);
}

#[test]
fn openings_merge_when_the_checker_treats_both_heads_as_one() {
    let src = "predicate P() predicate Q() predicate R() predicate F()
        postulate spec finish { P() implies F() }
        spec t { ((P() and Q()) and R() implies F()) and (P() and (Q() and R()) implies F()) }
        proof t { allow finish\nclose }";
    let r = run(src, &[]);
    assert_eq!(
        r["cases"][0]["lines"],
        json!(["P implies F by finish", "assume P and Q and R", "F by P"]),
        "{r}"
    );
}

#[test]
fn a_repeated_goal_without_an_instance_stays_open() {
    let goals = ["(P() implies Q())"; 17].join(" and ");
    let src = format!("predicate P() predicate Q() spec t {{ {goals} }} proof t {{ close }}");
    let r = run(&src, &[]);
    assert!(r["proposal"].is_null());
    assert!(r["error"].as_str().unwrap().contains("Still need"), "{r}");
}

#[test]
fn no_case_join_without_both_arms_and_the_disjunction() {
    let src = from_scratch(
        include_str!("../../examples/steps/cover.caf"),
        "either, left, right",
    );
    let r = run(&src, &[]);
    assert_eq!(
        r["cases"][0]["lines"],
        json!([
            "A or B by either",
            "F by cases {",
            "A { F by left }",
            "B { F by right }",
            "}"
        ])
    );
    for keep in ["either, left", "either, right", "left, right"] {
        assert!(run(&src.replace("either, left, right", keep), &[])["proposal"].is_null());
    }
}

#[test]
fn a_shared_alternative_uses_the_observed_disjunction_in_either_order() {
    let src = "predicate A() predicate B() predicate C()
        postulate spec split { A() or B() }
        postulate spec bc { B() implies C() }
        spec t { A() or C() } proof t { allow split, bc\nclose }";
    for split in ["A() or B()", "B() or A()"] {
        let r = run(&src.replace("A() or B()", split), &[]);
        let or = split.replace("()", "");
        let lines = r["cases"][0]["lines"].as_array().unwrap();
        assert_eq!(lines[0], format!("{or} by split"), "{r}");
        for line in ["A or C by cases {", "A { A or C by A }", "C by bc"] {
            assert!(lines.contains(&json!(line)), "{r}");
        }
    }
    for keep in ["split", "bc"] {
        assert!(run(&src.replace("split, bc", keep), &[])["proposal"].is_null());
    }
}

#[test]
fn refutation_needs_both_signs_before_eliminating_an_alternative() {
    let src = from_scratch(
        include_str!("../../examples/steps/dead.caf"),
        "either, ax, anx, right",
    );
    let events = [
        "requested (r3 v0)",
        "requested (r0 v0)",
        "requested (r2 v0)",
        "requested (r1 v0)",
    ];
    let r = run(&src, &events);
    assert_eq!(
        r["cases"][0]["lines"],
        json!([
            "A(a) or B(a) by either(a)",
            "B(a) implies C(a) by right(a)",
            "if A(a) {",
            "X(a) by ax(a)",
            "not X(a) by anx(a)",
            "false by lnc(X(a))",
            "}",
            "B(a) by not A(a)",
            "C(a) by B(a)"
        ])
    );
    assert_eq!(r["lines"][1]["observed"]["event"], 0);
    for i in 0..events.len() {
        let mut missing = events.to_vec();
        missing.remove(i);
        assert!(run(&src, &missing)["proposal"].is_null());
    }
}

#[test]
fn complementary_cases_use_the_ground_pivot_and_both_observations() {
    let src = from_scratch(
        include_str!("../../examples/steps/routing.caf"),
        "expedite, archive",
    );
    let events = ["requested (r0 v0)", "requested (r1 v0)"];
    let r = run(&src, &events);
    let texts = ["Routed(x) by cases {", "Urgent(x) {", "else {"];
    for (text, line) in texts.iter().zip([0, 1, 2]) {
        let said = r["lines"][line]["text"].as_str().unwrap();
        assert!(said.starts_with(text), "{r}");
    }
    assert!(r["lines"][0]["observed"].is_null());
    assert_eq!(r["lines"][0]["reason"], "by cases");
    assert_eq!(r["lines"][1]["observed"]["event"], 0);
    for event in events {
        assert!(run(&src, &[event])["proposal"].is_null());
    }
}

#[test]
fn identity_goals_close_without_a_request() {
    for goal in [
        "P() implies P()",
        "(P() and P()) or not P()",
        "P() implies (P() or P())",
        "P() iff (P() and P())",
    ] {
        closes(&format!(
            "predicate P() spec t {{ {goal} }} proof t {{ close }}"
        ));
    }
}
