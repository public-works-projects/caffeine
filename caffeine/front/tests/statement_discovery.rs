use caffeine_discovery::Observation;
use caffeine_front::session::run_with_solver;
use serde_json::{Value, json};

fn observe(answer: &str, events: &[&str]) -> Observation {
    Observation {
        output: format!("{answer}\n"),
        assertions: vec!["[]".into(); 3],
        events: events.iter().map(|event| (*event).to_owned()).collect(),
        ..Observation::default()
    }
}

fn source_span(source: &str, page: &Value) -> String {
    let start = page["source_range"]["start"].as_u64().unwrap() as usize;
    let end = page["source_range"]["end"].as_u64().unwrap() as usize;
    source[start..end].trim().to_owned()
}

const CHAIN: &str = "sort A
constant a: A
predicate P(A)
predicate Q(A)
predicate R(A)
spec seed(x: A) { P(x) }
postulate seed
spec step(x: A) { P(x) implies Q(x) }
postulate step
spec finish(x: A) { Q(x) implies R(x) }
postulate finish
spec demo() { R(a) }
proof demo {
    allow seed
    close P(a)
    .
    allow step
    close Q(a)
    .
    allow finish
    close
}";

#[test]
fn one_action_repairs_two_intermediate_checks_and_the_final_goal() {
    let mut calls = 0;
    let result = run_with_solver(CHAIN, true, |query| {
        let rules = ["seed", "step", "finish"];
        let rule = rules[calls];
        for offered in rules {
            assert_eq!(
                query.contains(&format!(":qid {offered}")),
                rule == offered,
                "{query}"
            );
        }
        assert_eq!(query.contains("(assert (P a))"), calls > 0, "{query}");
        assert_eq!(query.contains("(assert (Q a))"), calls > 1, "{query}");
        calls += 1;
        Ok(observe("unsat", &[&format!("requested ({rule} a)")]))
    })
    .unwrap();
    assert_eq!(calls, 3);
    verify_trace(&result);
    assert_eq!(result["checked"], false);
    let pages = result["cases"].as_array().unwrap();
    assert_eq!(pages.len(), 3);
    for (i, page) in pages.iter().enumerate() {
        assert_eq!(page["check_index"], [json!(0), json!(1), Value::Null][i]);
        assert_eq!(page["checked"], false);
        assert_eq!(
            page["dependencies"],
            if i == 0 { json!([]) } else { json!(["demo"]) }
        );
        let expected = ["use seed(a)", "use step(a)", "use finish(a)"][i];
        assert_eq!(page["lines"], json!([expected]));
        let preview = page["preview_effects"].as_array().unwrap();
        assert_eq!(preview.len(), if i == 2 { 1 } else { 2 }, "{preview:?}");
    }
    assert_eq!(source_span(CHAIN, &pages[0]), "close P(a)");
    assert_eq!(source_span(CHAIN, &pages[1]), "close Q(a)");
    assert!(source_span(CHAIN, &pages[2]).ends_with("close"));
    assert!(!pages[0]["diagnostic"].as_str().unwrap().is_empty());
    assert_eq!(pages[1]["diagnostic"], "");
    assert!(
        pages[1]["origins"]
            .to_string()
            .contains("Checked statement 1")
    );
    assert!(
        pages[2]["origins"]
            .to_string()
            .contains("Checked statement 2")
    );
    let proposal = result["proposal"].as_str().unwrap();
    let replay = run_with_solver(proposal, true, |_| {
        panic!("proposal must replay without Z3")
    })
    .unwrap();
    assert_eq!(replay["checked"], true);
}

#[test]
fn an_earlier_failed_check_never_sees_a_later_use_or_permission() {
    let source = "sort A
constant a: A
predicate P(A)
spec later(x: A) { P(x) }
postulate later
spec demo() { P(a) }
proof demo {
    close P(a)
    allow later
    use later(a)
    close
}";
    let mut calls = 0;
    let result = run_with_solver(source, true, |query| {
        calls += 1;
        assert!(query.contains("(assert (not (P a)))"), "{query}");
        assert!(!query.contains("(assert (P a))"), "{query}");
        assert!(!query.contains(":qid later"), "{query}");
        Ok(observe("unsat", &["requested (later a)"]))
    })
    .unwrap();
    assert_eq!(calls, 1);
    assert_eq!(result["cases"][0]["check_index"], 0);
    assert_eq!(
        result["cases"][0]["untranslatable_events"][0]["reason"],
        "fact_not_offered"
    );
    assert!(result["proposal"].is_null());
}

#[test]
fn a_later_authored_use_does_not_suppress_the_same_use_before_a_check() {
    let source = "sort A
constant a: A
predicate P(A)
spec seed() { P(a) }
postulate seed
spec demo() { P(a) }
proof demo {
    allow seed
    close P(a)
    use seed
    close
}";
    let result = run_with_solver(source, true, |_| Ok(observe("unsat", &[]))).unwrap();
    let page = &result["cases"][0];
    assert_eq!(page["lines"], json!(["use seed"]));
    assert_eq!(page["preview_effects"].as_array().unwrap().len(), 2);
    let proposed = result["proposal"].as_str().unwrap();
    assert!(proposed.contains("use seed\n    close P(a)\n    use seed"));
}

#[test]
fn a_failed_check_does_not_skip_an_independent_arm() {
    let source = "data T = Left | Right
predicate P(T)
spec seed() { P(Right) }
postulate seed
spec demo(t: T) { P(t) }
proof demo {
    match t {
        Left {
            close P(Left)
            close
        }
        Right {
            allow seed
            close P(Right)
            close
        }
    }
}";
    let mut calls = 0;
    let result = run_with_solver(source, true, |query| {
        calls += 1;
        if calls == 1 {
            assert!(query.contains("(not (P Left))"), "{query}");
            assert!(!query.contains("(assert (P Right))"), "{query}");
            Ok(observe("sat", &[]))
        } else {
            assert!(query.contains("(not (P Right))"), "{query}");
            assert!(query.contains("(assert (P Right))"), "{query}");
            Ok(observe("unsat", &[]))
        }
    })
    .unwrap();
    assert_eq!(calls, 2);
    assert_eq!(result["cases"][0]["name"], "Left");
    assert_eq!(result["cases"][1]["name"], "Right");
    assert_eq!(result["cases"][1]["check_index"], 0);
    assert_eq!(result["cases"][1]["lines"], json!(["use seed"]));
    assert!(result["cases"][1].get("preview_effects").is_none());
    assert!(result["proposal"].is_null());
}

#[test]
fn arithmetic_suggestions_refute_the_intermediate_target() {
    let source = "spec demo(x: Int) {
    h: x >= 1
    show true
}
proof demo {
    close x + 1 >= 2
    close
}";
    let result = run_with_solver(source, true, |query| {
        assert!(query.contains("(not (>= (+ x 1) 2))"), "{query}");
        Ok(observe("unsat", &[]))
    })
    .unwrap();
    let page = &result["cases"][0];
    assert_eq!(page["check_index"], 0);
    assert_eq!(page["arithmetic_origin"]["kind"], "source");
    assert!(page["lines"][0].as_str().unwrap().contains("@goal"));
    assert_eq!(page["preview_effects"].as_array().unwrap().len(), 2);
    assert!(result["proposal"].as_str().is_some());
}

#[test]
fn a_dot_preserves_ordinary_rows_and_checked_statements_but_goal_rows_expire() {
    let source = "spec demo(x: Int) {
    h: x >= 1
    show x >= 2
}
proof demo {
    arith ordinary: x >= 1 by lin 1 h
    arith private: x < 1 by lin 1 @goal
    close x >= 1
    .
    close
}";
    let mut calls = 0;
    let result = run_with_solver(source, true, |query| {
        calls += 1;
        assert!(query.contains("(assert (>= x 1))"), "{query}");
        assert!(!query.contains("(assert (< x 1))"), "{query}");
        Ok(observe("sat", &[]))
    })
    .unwrap();
    assert_eq!(calls, 1);
    let page = &result["cases"][0];
    assert!(page["check_index"].is_null());
    let origins = page["origins"].as_array().unwrap();
    assert!(origins.contains(&json!("Premise ordinary")), "{origins:?}");
    assert!(
        origins.contains(&json!("Checked statement 1")),
        "{origins:?}"
    );
    assert!(!origins.contains(&json!("Premise private")), "{origins:?}");
    assert!(result["proposal"].is_null());
}

#[test]
fn budget_failure_before_a_witness_never_queries_later_offers() {
    let mut source = String::from(
        "spec choose { exists z: Int. z >= 0 }
postulate choose
spec example { true }
proof example {
",
    );
    for i in 0..4097 {
        source.push_str(&format!("    arith r{i}: 0 = 0 by norm\n"));
    }
    source.push_str("    use choose with x\n    close x >= 0\n    allow choose\n    close\n}");
    for example in [source.replace("close x >= 0", "close true"), source] {
        let failure = run_with_solver(&example, true, |_| {
            panic!("The check is unreachable, even when its target is already well typed")
        })
        .unwrap_err();
        assert!(failure.contains("pending statement"), "{failure}");
        assert!(failure.contains("budget"), "{failure}");
    }
}

fn verify_trace(result: &Value) {
    let trace = &result["trace"];
    let steps = trace["steps"].as_array().unwrap();
    let solvers: Vec<_> = steps
        .iter()
        .filter(|step| step["kind"] == "solver")
        .collect();
    assert_eq!(solvers.len(), 3);
    let mut source = CHAIN.to_owned();
    for (i, step) in solvers.iter().enumerate() {
        assert_eq!(step["case"], i);
        assert_eq!(step["revision"], i);
        let edit = &trace["edits"][i];
        let at = edit["inserted"]["start"].as_u64().unwrap() as usize;
        assert_eq!(edit["before"], i);
        assert_eq!(edit["after"], i + 1);
        source.insert_str(at, edit["text"].as_str().unwrap());
        let line = &edit["lines"][0];
        let producer = &steps[line["choice"].as_u64().unwrap() as usize];
        let candidate =
            &producer["input"]["candidates"][line["candidate"].as_u64().unwrap() as usize];
        assert_eq!(candidate["event_indices"], json!([0]));
        assert_eq!(candidate["lines"], result["cases"][i]["lines"]);
    }
    assert_eq!(result["proposal"], source);
    let final_check = steps
        .iter()
        .find(|s| s["kind"] == "proposal_replay")
        .unwrap();
    assert_eq!(final_check["revision"], 3);
    assert_eq!(final_check["outcome"], "checked");
}
