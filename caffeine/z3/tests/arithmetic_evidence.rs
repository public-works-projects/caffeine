#![forbid(unsafe_code)]

use serde_json::Value;

#[path = "arithmetic_evidence/rewrites.rs"]
mod rewrites;
#[path = "arithmetic_evidence/words.rs"]
mod words;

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
fn integer_cut_keeps_unweighted_support_and_links_the_exact_hnf_rows() {
    let events = arithmetic_events(FRACTIONAL_SOLUTION, "unsat");
    let cut = events
        .iter()
        .position(|event| event["kind"] == "integer_cut")
        .expect("integer cut");
    let bound = checked_conclusion(&events[cut], false);
    assert_eq!(events[cut]["conclusion"]["negated"], false);
    assert_eq!(bound[1], "<=");
    assert_eq!(bound[4][1][1], "0");
    let hnf = &events[cut]["hnf"];
    assert_eq!(hnf["pre_floor"], "2/3");
    assert_eq!(hnf["floor"], "0");
    let support = events[cut]["rows"].as_array().unwrap();
    let terms = events[cut]["terms"].as_array().unwrap();
    let premises = hnf["premises"].as_array().unwrap();
    assert_eq!(premises.len(), 2);
    let mut linked = Vec::new();
    for premise in premises {
        assert_eq!(premise["coefficient"], "1/3");
        assert_eq!(premise["direction"], "upper");
        let row = premise["row"].as_u64().unwrap() as usize;
        linked.push(row);
        assert_eq!(support[row]["negated"], false);
        let atom = support[row]["atom"].as_u64().unwrap() as usize;
        assert_eq!(terms[atom][1], "<=");
        assert_eq!(terms[atom][4][1][1], "1");
    }
    linked.sort_unstable();
    assert_eq!(linked, [0, 1]);
    assert!(
        events[cut + 1..]
            .iter()
            .any(|event| event["kind"] == "linear_conflict")
    );
}

#[test]
fn integer_cut_with_a_shifted_sat_bound_keeps_only_support() {
    let events = arithmetic_events(
        "(declare-const x Int)
(declare-const y Int)
(assert (>= (+ (* 2 x) y) 1))
(assert (not (>= (+ (* 2 x) y) 2)))
(assert (= (+ x (* 2 y)) 1))
",
        "unsat",
    );
    let cut = events
        .iter()
        .find(|event| event["kind"] == "integer_cut")
        .expect("integer cut with a shifted SAT bound");
    checked_conclusion(cut, false);
    assert!(
        cut["rows"]
            .as_array()
            .unwrap()
            .iter()
            .any(|row| row["negated"] == true)
    );
    assert!(cut.get("hnf").is_none(), "{cut}");
}

#[test]
fn lower_bound_is_reversed_before_flooring_a_negative_sum() {
    let events = arithmetic_events(
        "(declare-const x Int)
(declare-const y Int)
(assert (>= (+ (* 1 x) (* -1 y)) 3))
(assert (= (+ x (* 2 y)) (- 2)))
(assert (= (+ (* 2 x) y) 1))
",
        "unsat",
    );
    let cut = events
        .iter()
        .find(|event| event["kind"] == "integer_cut")
        .unwrap();
    let atom = checked_conclusion(cut, false);
    assert_eq!(atom[1], "<=");
    assert_eq!(atom[4][0][1], "y");
    assert_eq!(atom[4][1][1], "-2");
    let hnf = &cut["hnf"];
    assert_eq!(hnf["pre_floor"], "-5/3");
    assert_eq!(hnf["floor"], "-2");
    let mut links = Vec::new();
    for p in hnf["premises"].as_array().unwrap() {
        assert_eq!(p["coefficient"], "1/3");
        links.push((p["row"].as_u64().unwrap(), p["direction"].as_str().unwrap()));
    }
    links.sort_unstable();
    assert_eq!(links, [(0, "lower"), (1, "upper")]);
}

#[test]
fn asymmetric_hnf_weights_follow_their_support_rows() {
    let events = arithmetic_events(
        "(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 2 x) y) 1))
(assert (= (+ x (* 3 y)) 1))
(assert (>= (+ (* 4 x) (* 2 y)) 2))
",
        "unsat",
    );
    let event = events
        .iter()
        .find(|event| event["kind"] == "integer_cut")
        .expect("asymmetric integer cut");
    let hnf = &event["hnf"];
    assert_eq!(hnf["pre_floor"], "3/5");
    assert_eq!(hnf["floor"], "0");
    let mut assignments = Vec::new();
    for premise in hnf["premises"].as_array().unwrap() {
        let row = premise["row"].as_u64().unwrap() as usize;
        let atom = event["rows"][row]["atom"].as_u64().unwrap() as usize;
        let terms = event["terms"][atom][4][0][4].as_array().unwrap();
        let product = terms.iter().find(|term| term[1] == "*").unwrap();
        let variable = product[4][1][1].as_str().unwrap();
        assignments.push((variable, premise["coefficient"].as_str().unwrap()));
    }
    assignments.sort_unstable();
    assert_eq!(assignments, [("x", "2/5"), ("y", "1/5")]);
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
