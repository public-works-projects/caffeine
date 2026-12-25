#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use serde_json::{Value, json};

const SYM: &str = include_str!("../../examples/steps/symmetry.open.caf");
const UNDO: &str = include_str!("../../examples/steps/oneToOne.open.caf");
const MIX: &str = include_str!("../../examples/steps/transport.open.caf");
const A: &str = "requested (r0 v0)";
const B: &str = "requested (r0 v1)";

fn run(source: &str, events: &[&str]) -> Value {
    let raw = suggest_steps_source(source, |_| {
        Ok(Observation {
            output: "unsat\n(:rlimit-count 1)".into(),
            events: events.iter().map(|e| e.to_string()).collect(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(reply["checked"], false);
    if let Some(proposal) = reply["proposal"].as_str() {
        let r: Value = serde_json::from_str(&caffeine_steps::check_source(proposal, 0)).unwrap();
        assert_eq!(r["checked"], true, "{proposal}");
    } else {
        assert!(reply["edit"].is_null());
        assert_eq!(reply["lines"], json!([]));
    }
    reply
}

#[test]
fn symmetry_closes_without_the_finder() {
    let reply: Value = serde_json::from_str(&suggest_steps_source(SYM, |_| {
        panic!("the checker closes this file by itself")
    }))
    .unwrap();
    assert_eq!(reply["checked"], true, "{reply}");
}

#[test]
fn only_the_two_undo_applications_are_observed() {
    for events in [&[A, B][..], &[B, A, B]] {
        let reply = run(UNDO, events);
        let lines = reply["lines"].as_array().unwrap();
        assert_eq!(lines.len(), 3, "{reply}");
        assert_eq!(lines.iter().filter(|l| !l["observed"].is_null()).count(), 2);
        assert_eq!(lines.last().unwrap()["constructed"]["formula"], "a = b");
        for l in lines {
            if l["constructed"]["kind"] == "substitution" {
                assert_eq!(l["constructed"]["premises"].as_array().unwrap().len(), 3);
                assert!(l["observed"].is_null());
            }
        }
    }
}

#[test]
fn missing_or_unlinked_instances_never_license_injectivity() {
    for events in [&[][..], &[A], &[B], &[A, "requested (r0 mystery)"]] {
        let reply = run(UNDO, events);
        assert!(reply["proposal"].is_null());
        assert!(reply["error"].as_str().unwrap().contains("do not connect"));
        if events.len() == 2 {
            assert!(
                reply["error"]
                    .as_str()
                    .unwrap()
                    .contains("could not be linked")
            );
        }
    }
}

#[test]
fn transport_wakes_a_blocked_rule_and_uses_its_exact_condition() {
    let reply = run(MIX, &["requested (r2 v0)", A, "requested (r1 v0)"]);
    assert_eq!(
        reply["cases"][0]["lines"],
        json!([
            "P(a) implies Q(f(a)) by lift(a)",
            "P(a) implies f(a) = g(a) by link(a)",
            "Q(g(a)) implies R(a) by reach(a)",
            "Q(g(a)) by f(a) = g(a)",
            "R(a) by Q(g(a))"
        ])
    );
    assert_eq!(
        reply["lines"][4]["constructed"]["premises"],
        json!(["Q(g(a))"])
    );
    let failed = run(MIX, &["requested (r2 v0)", "requested (r1 v0)"]);
    assert!(
        failed["error"]
            .as_str()
            .unwrap()
            .contains("reach(a), which needs Q(g(a))")
    );
}

#[test]
fn nested_congruence_mixed_orientation_and_repeated_arguments() {
    let pre = "sort A function f(A,A) -> A function a() -> A function b() -> A
        function c() -> A predicate P(A,A)
        postulate spec first { b() = a() } postulate spec second { c() = b() }
        postulate spec input { P(f(a(),b()), a()) }";
    for goal in [
        "a() = c()",
        "c() = a()",
        "P(f(c(),a()), c())",
        "f(f(a(),a()),a()) = f(f(c(),c()),c())",
    ] {
        let r = run(
            &format!(
                "{pre} spec trial {{ {goal} }} proof trial {{ allow first, second, input\nclose }}"
            ),
            &[],
        );
        assert!(r["proposal"].is_string(), "{goal} {}", r["error"]);
    }
}

#[test]
fn repeated_rounds_and_unseeded_cycles() {
    let source = "sort A function a() -> A function b() -> A function c() -> A
        predicate P(A) predicate Q(A) postulate spec seed { P(a()) }
        postulate spec eq { a() = b() }
        postulate spec link { P(b()) implies b() = c() }
        postulate spec finish { P(c()) implies Q(c()) }
        spec trial { Q(a()) } proof trial { allow seed, eq, link, finish\nclose }";
    assert!(run(source, &[])["proposal"].is_string());
    let cycle = source.replace(
        "postulate spec eq { a() = b() }",
        "postulate spec eq { Q(a()) implies a() = b() }",
    );
    assert!(run(&cycle, &[])["proposal"].is_null());
}

#[test]
fn does_not_confuse_predicates_or_rewrite_an_implication_body() {
    let src = "sort A function f(A) -> A predicate P(A) predicate Q(A)
        postulate spec eq(x:A,y:A) { x = y }
        spec trial(a:A,b:A) { P(a) implies (Q(b) implies P(b)) }
        proof trial { allow eq\nassume P(a)
        close }";
    // The planner now opens the inner implication. Substitution must
    // still apply to the atom, never to the unopened implication body.
    let r = run(src, &["requested (r0 v0 v1)"]);
    assert_eq!(
        r["cases"][0]["lines"],
        json!(["a = b by eq(a, b)", "assume Q(b)", "P(b) by a = b"])
    );
    assert!(run(src, &[])["proposal"].is_null());
    let src = src.replace("(Q(b) implies P(b))", "Q(b)");
    assert!(run(&src, &["requested (r0 v0 v1)"])["proposal"].is_null());
}

#[test]
fn middle_edge_extends_in_both_directions() {
    let source = "sort A function a() -> A function b() -> A function c() -> A function d() -> A
        postulate spec ba { b() = a() }
        postulate spec bc { b() = c() }
        postulate spec dc { d() = c() }
        spec trial { a() = d() } proof trial { allow ba, bc, dc\nclose }";
    let r = run(source, &[]);
    assert_eq!(
        r["cases"][0]["lines"],
        json!([
            "b = a by ba",
            "b = c by bc",
            "d = c by dc",
            "a = d by d = c"
        ])
    );
}

#[test]
fn stops_at_text_or_specialization_budget_even_on_exact_boundary() {
    for name in ["f".to_owned(), "f".repeat(120)] {
        // 32 syntax nodes each. After 2048 complete requests the next one
        // has no fuel, even though no earlier request failed to translate.
        let term = (0..30).fold("x".to_string(), |arg, _| format!("{name}({arg})"));
        let source = format!(
            "sort A function {name}(A) -> A predicate P(A)
            postulate spec known(x:A) {{ P({term}) }}
            spec trial(a:A) {{ P(a) }} proof trial {{ allow known\nclose }}"
        );
        let r = run(&source, &vec![A; 2049]);
        let error = r["error"].as_str().unwrap();
        assert!(error.contains("rule specialization limit"), "{error}");
        assert!(r["proposal"].is_null());
    }
}

#[test]
fn repeated_requests_with_long_arguments_count_once() {
    let name = "f".repeat(120);
    let term = (0..30).fold("x".to_string(), |arg, _| format!("{name}({arg})"));
    let source = format!(
        "sort A function {name}(A) -> A predicate P(A)
        postulate spec known(x:A) {{ P(x) implies P({term}) }}
        spec trial(x:A) {{ P(x) implies (P(x) implies P({term})) }}
        proof trial {{ allow known\nassume P(x)
            close }}"
    );
    let r = run(&source, &vec![A; 600]);
    assert!(r["proposal"].is_string(), "{}", r["error"]);
}

#[test]
fn missing_request_with_truncated_observations_is_inconclusive() {
    let r = run(UNDO, &[A, "truncated (observation_limit)"]);
    assert!(r["proposal"].is_null());
    assert!(
        r["error"]
            .as_str()
            .unwrap()
            .contains("observations were cut short")
    );
}

const LETTERS: &str = "sort A function f(A) -> A function h(A, A) -> A
    function a() -> A function b() -> A function c() -> A function d() -> A
    function e() -> A function g() -> A function k() -> A predicate P(A, A)\n";

/// The lines below the rules.
fn argued(rules: &[&str], goal: &str) -> Vec<String> {
    let mut source = LETTERS.to_owned();
    let names: Vec<_> = (0..rules.len()).map(|i| format!("r{i}")).collect();
    for (name, rule) in names.iter().zip(rules) {
        source += &format!("postulate spec {name} {{ {rule} }}\n");
    }
    let names = names.join(", ");
    source += &format!("spec goal {{ {goal} }}\nproof goal {{\nallow {names}\nclose\n}}\n");
    let reply = run(&source, &[]);
    assert_eq!(reply["explained"], true, "{reply}");
    let lines = reply["cases"][0]["lines"].as_array().unwrap();
    let lines = lines[rules.len()..].iter();
    lines
        .map(|line| line.as_str().unwrap().to_owned())
        .collect()
}

#[test]
fn two_arguments_change_in_one_line() {
    // `h(b, c)` is written nowhere.
    let known = ["a = b", "c = d"];
    let line = "h(a, c) = h(b, d) by a = b and c = d";
    assert_eq!(argued(&known, "h(a, c) = h(b, d)"), [line]);
    let line = "f(h(a, c)) = f(h(b, d)) by a = b and c = d";
    assert_eq!(argued(&known, "f(h(a, c)) = f(h(b, d))"), [line]);
    let line = "P(b, d) by a = b and c = d";
    assert_eq!(argued(&["a = b", "c = d", "P(a, c)"], "P(b, d)"), [line]);
}

#[test]
fn a_long_chain_is_cut_from_the_left() {
    let known = ["a = b", "b = c", "c = d", "d = e", "e = g", "g = k"];
    let lines = ["a = d by c = d", "a = g by a = d", "a = k by a = g"];
    assert_eq!(argued(&known, "a = k"), lines);
    let known = ["a = b", "b = e", "c = d", "d = g"];
    let lines = [
        "a = e by b = e",
        "c = g by d = g",
        "h(a, c) = h(e, g) by a = e and c = g",
    ];
    assert_eq!(argued(&known, "h(a, c) = h(e, g)"), lines);
}
