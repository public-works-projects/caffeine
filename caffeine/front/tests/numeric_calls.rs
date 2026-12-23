//! R-TERM-05. The query may include only the conditional result of an
//! independently licensed call. A solver verdict cannot license one.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::Value;

const COUNT: &str = include_str!("../../examples/count_up.caf");

fn inspect(source: &str, events: &[&str]) -> Value {
    let text = suggest_source(source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            assertions: vec!["[]".into(); 3],
            events: events.iter().map(|s| s.to_string()).collect(),
            ..Observation::default()
        })
    });
    let result: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(result["status"], "open", "{result}");
    if let Some(edited) = result["proposal"].as_str() {
        let answer: Value = serde_json::from_str(&check_source(edited)).unwrap();
        assert_eq!(answer["status"], "checked", "{edited}\n{answer}");
    }
    result
}

fn missing_call() -> String {
    COUNT
        .lines()
        .filter(|line| {
            !["arith smaller:", "close 0 <= limit", "use countUp("]
                .iter()
                .any(|start| line.trim_start().starts_with(start))
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

#[test]
fn find_the_call_and_its_missing_arithmetic_together() {
    let result = inspect(&missing_call(), &[]);
    let source = result["proposal"].as_str().expect("countUp repair");
    let drop = source.find("by norm").unwrap();
    let close = source
        .find("close 0 <= limit - i and limit - (i + 1) < limit - i")
        .unwrap();
    let call = source.find("use countUp(i + 1, limit)").unwrap();
    assert!(drop < close && close < call);
    let page = &result["cases"][1];
    assert!(page["origins"].to_string().contains("Numeric candidate"));
    assert!(!page["effects"].to_string().contains("use countUp("));
    assert!(!page["checked"].as_bool().unwrap());
    assert!(!source.contains("@goal"));
}

#[test]
fn an_authorized_earlier_whole_claim_is_reused() {
    let result = inspect(
        &COUNT.replace("        use countUp(i + 1, limit)\n", ""),
        &[],
    );
    let source = result["proposal"].as_str().expect("countUp call");
    assert!(source.contains("use countUp(i + 1, limit)"));
    assert_eq!(source.matches("close 0 <= limit").count(), 1);
    assert_eq!(source.matches("by norm").count(), 1);
}

#[test]
fn a_candidate_and_a_solver_instance_must_replay_together() {
    let source = missing_call().replace("use step(i, limit)", "allow step");
    let result = inspect(&source, &["requested (step i limit)"]);
    let proposal = result["proposal"]
        .as_str()
        .expect("step and recursive call");
    assert!(proposal.contains("use step(i, limit)"));
    assert!(proposal.contains("use countUp(i + 1, limit)"));
}

#[test]
fn an_inserted_decrease_does_not_count_as_progress_on_an_authored_statement() {
    let source = missing_call().replace(
        "        close\n",
        "        close reached(i, limit)\n        close\n",
    );
    let result = inspect(&source, &[]);
    let proposed = result["proposal"].as_str().expect("repair at statement");
    assert!(
        proposed.find("use countUp(i + 1, limit)").unwrap()
            < proposed.find("close reached(i, limit)").unwrap()
    );
    let unrelated = source.replace("close reached(i, limit)", "close false");
    let failure = inspect(&unrelated, &[]);
    assert!(failure["proposal"].is_null());
    assert!(
        failure["cases"][1]["lines"].as_array().unwrap().is_empty(),
        "{failure}"
    );
}

#[test]
fn failure_to_prove_the_floor_keeps_the_call_out_of_the_query() {
    let source = missing_call().replace("        use countUpFloor(i, limit)\n", "");
    let result = inspect(&source, &["requested (countUp (+ i 1) limit)"]);
    assert!(result["proposal"].is_null(), "{result}");
    let page = &result["cases"][1];
    assert!(
        !page["origins"]
            .to_string()
            .contains("Numeric candidate · use countUp(i + 1, limit)")
    );
    assert!(!page["smt"].as_str().unwrap().contains(":qid countUp"));
}

#[test]
fn a_recursive_spec_does_not_supply_its_own_initial_fact() {
    let source = "predicate P(Int)
spec impossible(n: Int) { P(n) }
proof impossible {
    decreases n
    allow impossible
    close
}";
    let result = inspect(source, &["requested (impossible n)"]);
    assert!(result["proposal"].is_null());
    let page = &result["cases"][0];
    assert!(!page["origins"].to_string().contains("Numeric candidate"));
    assert!(!page["smt"].as_str().unwrap().contains(":qid impossible"));
}

#[test]
fn a_branch_can_use_its_unnamed_floor_and_still_needs_the_full_decrease() {
    let source = "predicate Done(Int)
spec base(n: Int) { not (0 <= n) implies Done(n) }
postulate base
spec step(n: Int) { Done(n - 1) implies Done(n) }
postulate step
spec down(n: Int) { Done(n) }
proof down {
    decreases n
    if 0 <= n {
        use step(n)
    } else {
        use base(n)
    }
    close
}";
    let result = inspect(source, &[]);
    let proposed = result["proposal"].as_str().expect("downward branch repair");
    assert!(proposed.contains("close 0 <= n and n - 1 < n"));
    assert!(proposed.contains("use down(n - 1)"));
    assert!(!proposed.contains("@guard"));
    assert!(result["cases"][1]["lines"].as_array().unwrap().is_empty());
    let negative = inspect(&source.replace("if 0 <= n {", "if n < 0 {"), &[]);
    assert!(negative["proposal"].is_null());
}

#[test]
fn a_decrease_does_not_discharge_the_callees_premise() {
    let source = "predicate Done(Int)
spec down(n: Int) {
    floor: 0 <= n
    step: Done(n - 1) implies Done(n)
    show Done(n)
}
proof down {
    decreases n
    close
}";
    let result = inspect(source, &[]);
    let page = &result["cases"][0];
    assert!(page["origins"].to_string().contains("Numeric candidate"));
    assert!(page["smt"].as_str().unwrap().contains("(assert (=>"));
    assert!(result["proposal"].is_null());
}

#[test]
fn arithmetic_can_use_the_committed_call_to_finish_the_original_target() {
    let source = "function cost(Int) -> Int
spec step(n: Int) { cost(n) <= cost(n - 1) + 1 }
postulate step
spec base(n: Int) { not (0 <= n) implies cost(n) <= n }
postulate base
spec cheap(n: Int) { cost(n) <= n }
proof cheap {
    decreases n
    if 0 <= n {
        use step(n)
    } else {
        use base(n)
    }
    close
}";
    let result = inspect(source, &[]);
    let proposed = result["proposal"]
        .as_str()
        .expect("recursive arithmetic proof");
    let call = proposed.find("use cheap(n - 1)").unwrap();
    assert!(proposed[..call].contains("close 0 <= n and n - 1 < n"));
    assert!(!proposed[..call].contains("@goal"));
    assert!(proposed[call..].contains("@2"));
    assert_eq!(result["cases"][0]["arithmetic_origin"]["kind"], "source");
    let missing = inspect(&source.replace("        use step(n)\n", ""), &[]);
    assert!(missing["proposal"].is_null());
}

#[test]
fn recursive_suggestion_retains_the_tuple_and_accounts_for_the_bare_offer() {
    let src = COUNT
        .replace("spec countUp(", "spec countUp[A](")
        .replace("use countUp(i + 1, limit)", "allow countUp");
    let result = inspect(&src, &[]);
    let proposal = result["proposal"].as_str().unwrap();
    assert!(proposal.contains("use countUp[A](i + 1, limit)"));
    assert_eq!(result["cases"][1]["unused_allows"], serde_json::json!([]));
}
