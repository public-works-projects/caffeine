use caffeine_front::service::{suggest_source, termination_source};
use serde_json::Value;

const SWAP: &str = include_str!("../../examples/swap.caf");
const OPEN: &str = include_str!("../../examples/swap.open.caf");

fn steps(reply: &Value) -> &[Value] {
    reply["trace"]["steps"].as_array().unwrap()
}

fn step<'a>(reply: &'a Value, kind: &str) -> &'a Value {
    steps(reply)
        .iter()
        .find(|step| step["kind"] == kind)
        .unwrap()
}

#[test]
fn measure_attempts_lead_to_a_replayed_combined_revision() {
    let reply: Value = serde_json::from_str(&termination_source(OPEN)).unwrap();
    let group = &reply["groups"][0];
    let table = step(&reply, "call_table");
    assert_eq!(table["group"], 0);
    assert_eq!(
        table["output"]["row_count"],
        group["rows"].as_array().unwrap().len()
    );
    let search = step(&reply, "measure_search");
    assert_eq!(search["outcome"], "ok");
    let families: Vec<_> = steps(&reply)
        .iter()
        .filter(|step| step["kind"] == "measure_family" && step["input"]["family"] != "rank")
        .collect();
    assert!(families.iter().any(|step| step["outcome"] == "rejected"));
    let chosen = families.last().unwrap();
    assert_eq!(chosen["input"]["family"], "multiset");
    assert_eq!(chosen["outcome"], "ok");
    for family in families {
        assert_eq!(family["parent"], search["id"]);
        let remaining = family["input"]["work_remaining"].as_u64().unwrap();
        assert!(family["cost"]["work"]["units"].as_u64().unwrap() <= remaining);
    }
    let edit = step(&reply, "measure_edit");
    assert_eq!(edit["output"]["lines"], group["proposal"]);
    let range = &edit["output"]["ranges"]["countdown"];
    assert_eq!(range["start"], OPEN.find("allow stop").unwrap());
    assert_eq!(range["start"], range["end"]);
    assert_eq!(edit["revision"], 0);
    let replay = step(&reply, "termination_replay");
    assert_eq!(replay["outcome"], "accepted");
    assert!(replay["group"].is_null());
    assert_eq!(replay["revision"], 1);
    assert_eq!(replay["output"]["status"], reply["edited_status"]);
    assert_eq!(reply["edited"], SWAP);
}

#[test]
fn an_open_combined_replay_does_not_erase_the_measure_proposal() {
    let tail = "\nspec later { false }\nproof later { close }\n";
    let reply: Value = serde_json::from_str(&termination_source(&format!("{OPEN}{tail}"))).unwrap();
    assert_eq!(
        step(&reply, "termination_check")["output"]["status"],
        "input-error"
    );
    assert_eq!(step(&reply, "measure_edit")["outcome"], "ok");
    let replay = step(&reply, "termination_replay");
    assert_eq!(replay["outcome"], "rejected");
    assert_eq!(replay["output"]["status"], "open");
    assert_eq!(reply["edited_status"], "open");
}

#[test]
fn discovery_profiles_its_call_table_without_running_measure_search() {
    let reply: Value = serde_json::from_str(&suggest_source(SWAP, |_| {
        panic!("unexpected solver invocation")
    }))
    .unwrap();
    let table = step(&reply, "call_table");
    assert_eq!(table["group"], 0);
    assert_eq!(table["revision"], 0);
    assert!(table["case"].is_null());
    assert_eq!(reply["groups"][0]["trace_steps"][0], table["id"]);
    assert!(
        steps(&reply).iter().all(|step| {
            step["kind"] != "measure_search" && step["kind"] != "termination_replay"
        })
    );
}

#[test]
fn group_steps_link_to_the_submitted_spec_and_measure_even_on_failure() {
    for (source, anchor) in [(OPEN, "allow stop"), (SWAP, "decreases")] {
        let text = format!("// λ\n{source}").replace('\n', "\r\n");
        let reply: Value = serde_json::from_str(&termination_source(&text)).unwrap();
        let table = step(&reply, "call_table");
        assert!(table["cost"]["start_us"].is_u64());
        let location = &reply["groups"][0]["locations"][0];
        assert_eq!(location["name"], "countdown");
        assert_eq!(location["line"], 12);
        assert_eq!(location["column"], 1);
        let range = &location["measure_range"];
        assert_eq!(range["start"], text.find(anchor).unwrap());
        assert_eq!(range["start"] == range["end"], source == OPEN);
    }
    let broken = OPEN.replace("use countdown(m, k)", "use countdown(m, missing)");
    let reply: Value = serde_json::from_str(&termination_source(&broken)).unwrap();
    assert_eq!(step(&reply, "call_table")["outcome"], "rejected");
    let group = &reply["groups"][0];
    assert!(group["rows"].is_null());
    assert_eq!(group["locations"][0]["line"], 11);
}
