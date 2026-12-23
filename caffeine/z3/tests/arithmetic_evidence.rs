#![forbid(unsafe_code)]

use serde_json::Value;

#[path = "arithmetic_evidence/rewrites.rs"]
mod rewrites;

// The native bridge accepts only one query per process. Use the libtest
// binary as a scratch worker to preserve the same one-shot contract.
#[cfg(not(target_os = "emscripten"))]
const QUERY: &str = "CAFFEINE_ARITHMETIC_TEST_QUERY";
#[cfg(not(target_os = "emscripten"))]
const REPLY: &str = "CAFFEINE_ARITHMETIC_TEST_REPLY ";

#[cfg(not(target_os = "emscripten"))]
#[test]
#[ignore = "spawned once per arithmetic query"]
fn arithmetic_query_child() {
    let Ok(input) = std::env::var(QUERY) else {
        return;
    };
    let report = caffeine_z3::solve(&input).unwrap();
    let data = serde_json::json!([report.output, report.assertions, report.events]);
    println!("\n{REPLY}{data}");
}

#[cfg(not(target_os = "emscripten"))]
fn solve_fresh(input: &str) -> caffeine_z3::Observation {
    let result = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "arithmetic_query_child",
            "--ignored",
            "--nocapture",
        ])
        .env(QUERY, input)
        .output()
        .unwrap();
    let stdout = String::from_utf8(result.stdout).unwrap();
    assert!(
        result.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let json = stdout
        .lines()
        .find_map(|line| line.strip_prefix(REPLY))
        .expect("child observation");
    let (output, assertions, events) = serde_json::from_str(json).unwrap();
    caffeine_z3::Observation {
        output,
        assertions,
        events,
    }
}

#[cfg(target_os = "emscripten")]
fn solve_fresh(input: &str) -> caffeine_z3::Observation {
    caffeine_z3::solve(input).unwrap()
}

#[test]
fn emits_weighted_terms_for_a_classic_linear_conflict() {
    let observed = solve_fresh(
        "; caffeine-close
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (>= (+ x (* -2 y)) 2))
(assert (>= y (+ (* 3 z) 2)))
(assert (not (>= (+ x (* -6 z)) 6)))
",
    );
    assert_eq!(observed.output.lines().next(), Some("unsat"));
    assert_eq!(observed.assertions.len(), 3);
    let event = observed
        .events
        .iter()
        .find(|event| event.starts_with(r#"arithmetic {"kind":"linear_conflict","#))
        .expect("linear conflict observation");
    assert!(event.starts_with(r#"arithmetic {"kind":"linear_conflict","rows":["#));
    assert!(event.contains(r#""coefficient":"2""#), "{event}");
    assert!(
        event.contains(r#""negated":false,"assertion":0"#),
        "{event}"
    );
    assert!(event.contains(r#""negated":true,"assertion":2"#), "{event}");
    assert_eq!(event.matches(r#""assertion":"#).count(), 2, "{event}");
    for variable in ["x", "y", "z"] {
        let term = format!(r#"["app","{variable}",49167,"Int",[]]"#);
        assert!(event.contains(&term), "{event}");
    }
}

const LOWER_BOUNDS: &str = "\
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const flag Bool)
(assert (>= (- x (* 2 y)) 2))
(assert (>= y (+ (* 3 z) 2)))
";

const FRACTIONAL_SOLUTION: &str = "\
(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 2 x) y) 1))
(assert (= (+ x (* 2 y)) 1))
(assert (>= (+ (* 4 x) (* 2 y)) 2))
";

fn observe_arithmetic(body: &str, verdict: &str) -> caffeine_z3::Observation {
    let observed = solve_fresh(&format!("; caffeine-close\n{body}"));
    assert_eq!(observed.output.lines().next(), Some(verdict));
    assert!(
        observed
            .output
            .lines()
            .any(|line| line.starts_with("(:rlimit-count "))
    );
    assert_eq!(observed.assertions.len(), 3);
    assert!(
        observed
            .events
            .iter()
            .all(|event| !event.starts_with("truncated "))
    );
    observed
}

fn read_arithmetic(observed: &caffeine_z3::Observation) -> impl Iterator<Item = Value> + '_ {
    observed
        .events
        .iter()
        .filter_map(|event| event.strip_prefix("arithmetic "))
        .map(|json| serde_json::from_str(json).expect("typed arithmetic JSON"))
}

fn arithmetic_events(body: &str, verdict: &str) -> Vec<Value> {
    read_arithmetic(&observe_arithmetic(body, verdict))
        .filter(|event| event["kind"] != "rewrite")
        .collect()
}

fn comparison_term(term: &Value) {
    assert_eq!(term[0], "app");
    assert_eq!(term[3], "Bool");
    assert!(
        matches!(term[1].as_str(), Some("<" | "<=" | ">" | ">=")),
        "{term}"
    );
    let args = term[4].as_array().expect("comparison arguments");
    assert_eq!(args.len(), 2);
    assert!(args.iter().all(|arg| arg[3] == "Int"), "{term}");
}

fn checked_conclusion(event: &Value, weighted: bool) -> &Value {
    let rows = event["rows"].as_array().expect("arithmetic rows");
    let terms = event["terms"].as_array().expect("indexed arithmetic terms");
    assert!(!rows.is_empty());
    let mut index = 0;
    for row in rows {
        if weighted {
            assert!(
                row["coefficient"]
                    .as_str()
                    .is_some_and(|coefficient| !coefficient.is_empty())
            );
        } else {
            assert!(
                row.get("coefficient").is_none(),
                "cut support has no coefficient: {row}"
            );
        }
        if row.get("atom").is_some() {
            assert_eq!(row["atom"], index);
            assert!(row["negated"].is_boolean());
            comparison_term(&terms[index]);
            index += 1;
        } else {
            assert_eq!(row["lhs"], index);
            assert_eq!(row["rhs"], index + 1);
            assert_eq!(terms[index][3], "Int");
            assert_eq!(terms[index + 1][3], "Int");
            index += 2;
        }
    }
    let conclusion = &event["conclusion"];
    assert_eq!(conclusion["atom"], index);
    assert!(conclusion["negated"].is_boolean());
    assert!(conclusion.get("assertion").is_none());
    assert_eq!(terms.len(), index + 1);
    comparison_term(&terms[index]);
    &terms[index]
}

#[test]
fn emits_the_watched_bound_with_weighted_support() {
    let script = format!("{LOWER_BOUNDS}(assert (or (>= (- x (* 6 z)) 6) flag))\n");
    let events = arithmetic_events(&script, "sat");
    let [event] = events.as_slice() else {
        panic!("expected one arithmetic event: {events:?}")
    };
    assert_eq!(event["kind"], "derived_bound");
    let bound = checked_conclusion(event, true);
    assert_eq!(event["conclusion"]["negated"], false);
    assert_eq!(bound[1], ">=");
    assert_eq!(bound[4][1][1], "6");
    let term = bound[4][0].to_string();
    for variable in ["x", "z"] {
        assert!(term.contains(&format!("\"{variable}\"")), "{term}");
    }
    let rows = event["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().any(|row| row["coefficient"] == "2"), "{rows:?}");
}

#[test]
fn integer_cut_keeps_its_conclusion_and_unweighted_support() {
    let events = arithmetic_events(FRACTIONAL_SOLUTION, "unsat");
    let cut = events
        .iter()
        .position(|event| event["kind"] == "integer_cut")
        .expect("integer cut");
    let bound = checked_conclusion(&events[cut], false);
    assert_eq!(events[cut]["conclusion"]["negated"], false);
    assert_eq!(bound[1], "<=");
    assert_eq!(bound[4][1][1], "0");
    assert!(
        events[cut + 1..]
            .iter()
            .any(|event| event["kind"] == "linear_conflict")
    );
}

#[test]
fn absence_of_a_watch_or_integer_cut_produces_no_inference_event() {
    assert!(arithmetic_events(LOWER_BOUNDS, "sat").is_empty());
    assert!(arithmetic_events(&FRACTIONAL_SOLUTION.replace("Int", "Real"), "sat").is_empty());
}

#[test]
fn a_locally_unsupported_bound_does_not_truncate_worker_evidence() {
    // The classic arithmetic solver propagates the watched bound using
    // internal nonnegativity of squares, with no replayable antecedent.
    let script = "\
(declare-const x Int)
(declare-const y Int)
(declare-const flag Bool)
(assert (or (>= (+ (* x x) (* y y)) (- 1)) flag))
";
    assert!(arithmetic_events(script, "sat").is_empty());
}
