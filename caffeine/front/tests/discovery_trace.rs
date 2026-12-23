//! Whole actions include local work, failed candidates, and every solver call.
#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::{Value, json};

const COUNT: &str = include_str!("../../examples/count_up.caf");
const CHOICE: &str = include_str!("../../examples/choice.caf");
const TWICE: &str = include_str!("../../examples/twice.open.caf");

fn all(reply: &Value) -> &[Value] {
    reply["trace"]["steps"].as_array().unwrap()
}

fn kind<'a>(reply: &'a Value, name: &str) -> Vec<&'a Value> {
    all(reply).iter().filter(|s| s["kind"] == name).collect()
}

fn validate(reply: &Value) {
    assert!(reply["trace"]["elapsed_us"].is_u64());
    assert_eq!(reply["trace"]["omitted_steps"], 0);
    let run_time = reply["trace"]["elapsed_us"].as_u64().unwrap();
    let mut previous = 0;
    for (id, step) in all(reply).iter().enumerate() {
        assert_eq!(step["id"], id);
        let start = step["cost"]["start_us"].as_u64().unwrap();
        let duration = step["cost"]["elapsed_us"].as_u64().unwrap();
        assert!(start >= previous && start + duration <= run_time);
        previous = start;
        assert!(step["outcome"].is_string());
        if let Some(parent) = step["parent"].as_u64() {
            assert!(parent < id as u64);
            let cost = &all(reply)[parent as usize]["cost"];
            // Start and elapsed are independently truncated to microseconds.
            let end = cost["start_us"].as_u64().unwrap() + cost["elapsed_us"].as_u64().unwrap();
            assert!(start + duration <= end + 1);
        }
        for dep in step["depends_on"].as_array().unwrap() {
            assert!(dep.as_u64().unwrap() < id as u64);
        }
        for (key, pages) in [("case", "cases"), ("group", "groups")] {
            if let Some(i) = step[key].as_u64() {
                let page = &reply[pages][i as usize];
                assert!(
                    page["trace_steps"]
                        .as_array()
                        .unwrap()
                        .contains(&step["id"])
                );
            }
        }
    }
}

fn answer(events: &[&str]) -> Observation {
    Observation {
        output: "unsat\n(:rlimit-count 321)\n".into(),
        events: events.iter().map(|s| s.to_string()).collect(),
        assertions: vec!["[]".into(); 3],
        ..Observation::default()
    }
}

fn inspect(source: &str, events: &[&str]) -> Value {
    let text = suggest_source(source, |_| Ok(answer(events)));
    let reply: Value = serde_json::from_str(&text).unwrap();
    validate(&reply);
    reply
}

#[test]
fn attempt_and_replay_survive_an_action_with_no_solver_invocation() {
    let source = COUNT
        .lines()
        .filter(|l| !l.contains("close 0 <= limit"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let reply = inspect(&source, &[]);
    assert_eq!(reply["proposal"], COUNT);
    assert!(kind(&reply, "solver").is_empty());
    assert_eq!(kind(&reply, "submitted_replay")[0]["outcome"], "open");
    assert_eq!(kind(&reply, "proposal_replay")[0]["outcome"], "checked");
    let edit = &reply["trace"]["edits"][0];
    let line = &edit["lines"][0];
    assert_eq!(
        all(&reply)[line["producer"].as_u64().unwrap() as usize]["kind"],
        "decrease_working"
    );
    let tables = kind(&reply, "call_table");
    assert_eq!(tables.len(), 1);
    assert_eq!(tables[0]["revision"], 0);
    assert!(kind(&reply, "measure_search").is_empty());
    assert!(
        inspect(COUNT, &[])["trace"]["edits"]
            .as_array()
            .unwrap()
            .is_empty()
    );
}

#[test]
fn the_solver_call_points_to_payload_and_has_separate_resource_costs() {
    let reply = inspect(TWICE, &["requested (step a)", "requested (step (f a))"]);
    let solver = kind(&reply, "solver");
    assert_eq!(solver.len(), 1);
    let s = solver[0];
    let page = &reply["cases"][s["case"].as_u64().unwrap() as usize];
    assert_eq!(page["events"].as_array().unwrap().len(), 2);
    assert_eq!(page["solver_result"], s["output"]);
    assert_eq!(
        s["cost"]["work"],
        json!({"rlimit":1_000_000,"rlimit_count":321})
    );
    assert!(page["smt"].as_str().unwrap().contains("step"));
    assert!(s.get("smt").is_none());
    assert!(
        kind(&reply, "hint_replay")
            .iter()
            .any(|s| s["outcome"] != "accepted")
    );
    let candidates = kind(&reply, "hint_candidates");
    assert_eq!(candidates[0]["output"]["retained"], json!([0, 1]));
    assert_eq!(reply["status"], "open");
    assert_eq!(kind(&reply, "proposal_replay")[0]["outcome"], "checked");
}

#[test]
fn failed_and_successful_guards_share_one_query() {
    let start = CHOICE.find("    if ").unwrap();
    let end = CHOICE.rfind("    close\n").unwrap();
    let mut source = CHOICE.to_owned();
    source.replace_range(start..end, "");
    let reply = inspect(&source, &[]);
    assert_eq!(reply["proposal"], CHOICE);
    assert_eq!(kind(&reply, "solver").len(), 1);
    let trials = kind(&reply, "recursive_guard");
    assert_eq!(trials.len(), 2);
    assert_ne!(trials[0]["outcome"], "accepted");
    assert_eq!(trials[1]["outcome"], "accepted");
    let edits = reply["trace"]["edits"].as_array().unwrap();
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["submitted_offset"], start);
    assert_eq!(edits[0]["inserted"], json!(start..end));
    let lines = edits[0]["lines"].as_array().unwrap();
    assert_eq!(lines.len(), 7);
    for (i, line) in lines.iter().enumerate() {
        let choice = &all(&reply)[line["choice"].as_u64().unwrap() as usize];
        match i {
            1 | 2 => assert_eq!(choice["input"]["arm"], "if"),
            4 | 5 => assert_eq!(choice["input"]["arm"], "else"),
            _ => assert_eq!(choice["id"], trials[1]["id"]),
        }
        let range = &line["range"];
        let a = range["start"].as_u64().unwrap() as usize;
        let b = range["end"].as_u64().unwrap() as usize;
        assert_eq!(
            &CHOICE[a..b],
            reply["cases"][0]["lines"][i].as_str().unwrap().trim()
        );
        assert_eq!(
            all(&reply)[line["producer"].as_u64().unwrap() as usize]["kind"],
            "reconstruction"
        );
    }
}

#[test]
fn an_unproductive_search_and_a_worker_failure_are_distinct() {
    let answer = inspect(TWICE, &[]);
    assert_eq!(kind(&answer, "reconstruction")[0]["outcome"], "open");
    assert!(answer["proposal"].is_null());
    let failed: Value =
        serde_json::from_str(&suggest_source(TWICE, |_| Err("worker stopped".into()))).unwrap();
    validate(&failed);
    let solver = kind(&failed, "solver")[0];
    assert_eq!(solver["outcome"], "failed");
    assert_eq!(solver["output"]["error"], "worker stopped");
    assert!(solver["cost"]["work"]["rlimit_count"].is_null());
    assert!(failed["proposal"].is_null());
    assert_eq!(failed["solver_failed"], true);
    assert!(kind(&failed, "proposal_replay").is_empty());
}

#[test]
fn malformed_input_records_the_failed_parse() {
    let reply = inspect("spec (", &[]);
    assert_eq!(all(&reply).len(), 1);
    assert_eq!(all(&reply)[0]["outcome"], "rejected");
    assert_eq!(reply["checked"], false);
    let plain: Value = serde_json::from_str(&check_source(COUNT)).unwrap();
    assert!(plain.get("trace").is_none());
}

#[test]
fn a_later_input_error_retains_the_earlier_solver_payload_and_tentative_edit() {
    let source = format!(
        "{TWICE}\nspec later() {{ false }}\nproof later {{\n    use missing\n    close\n}}\n"
    );
    let reply = inspect(&source, &["requested (step a)", "requested (step (f a))"]);
    assert!(reply["proposal"].is_null());
    assert_eq!(reply["checked"], false);
    let failure = all(&reply).last().unwrap();
    assert_eq!(failure["kind"], "goals", "{failure}");
    assert_eq!(failure["outcome"], "rejected");
    assert_eq!(failure["output"]["error"], reply["error"]);
    assert_eq!(reply["trace"]["edits"][0]["case"], 0);
    assert_eq!(kind(&reply, "solver")[0]["case"], 0);
    assert_eq!(reply["cases"][0]["events"].as_array().unwrap().len(), 2);
    assert_eq!(reply["cases"][0]["checked"], false);
    assert!(reply["cases"][0]["preview_effects"].is_null());
}
