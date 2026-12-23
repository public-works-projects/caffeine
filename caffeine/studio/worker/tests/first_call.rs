//! The mark on the first solver call of a module, built here beside the
//! module that makes it.

#[path = "../src/first.rs"]
mod first;

use std::sync::atomic::AtomicBool;

use serde_json::{Value, json};

fn run(kinds: &[&str]) -> String {
    let steps: Vec<Value> = kinds.iter().map(|kind| json!({ "kind": kind })).collect();
    json!({ "cases": [], "trace": { "steps": steps } }).to_string()
}

fn marked(reply: &str) -> Value {
    let reply: Value = serde_json::from_str(reply).unwrap();
    reply["trace"][first::KEY].clone()
}

#[test]
fn a_run_without_the_solver_leaves_the_next_first_call_the_first() {
    let called = AtomicBool::new(false);
    let quiet = first::mark(run(&["parse", "submitted_replay"]), &called);
    assert_eq!(marked(&quiet), Value::Null);
    let asked = first::mark(run(&["parse", "query", "solver", "solver"]), &called);
    assert_eq!(marked(&asked), json!(2));
    let again = first::mark(run(&["solver"]), &called);
    assert_eq!(marked(&again), Value::Null);
}

#[test]
fn a_reply_without_a_record_is_left_as_it_is() {
    let called = AtomicBool::new(false);
    let reply = json!({ "error": "no session", "cases": [] }).to_string();
    assert_eq!(first::mark(reply.clone(), &called), reply);
    assert_eq!(marked(&first::mark(run(&["solver"]), &called)), json!(0));
}
