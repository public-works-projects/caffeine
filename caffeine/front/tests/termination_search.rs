#![forbid(unsafe_code)]

use caffeine_front::service::{check_source, termination_source};
use serde_json::Value;

const DISTRACTORS: [&str; 9] = ["p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8", "p9"];

fn order(active_first: bool) -> Vec<&'static str> {
    if active_first {
        ["n", "m"].into_iter().chain(DISTRACTORS).collect()
    } else {
        DISTRACTORS.into_iter().chain(["n", "m"]).collect()
    }
}

fn parameters(positions: &[&str]) -> String {
    positions
        .iter()
        .map(|name| format!("{name}: N"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn arguments(positions: &[&str], first: &str, second: &str) -> String {
    positions
        .iter()
        .map(|name| match *name {
            "n" => first,
            "m" => second,
            _ => "Z",
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn flip_source(positions: &[&str], callee: &str, arguments: &str) -> String {
    let parameters = parameters(positions);
    format!(
        "data N = Z | S(N)
spec flip({parameters}) {{ n = n }}
proof flip {{
    match n {{
        Z {{ close }}
        S(k) {{
            use {callee}({arguments})
            close
        }}
    }}
}}
"
    )
}

fn swap_source(active_first: bool, descending: bool) -> String {
    let positions = order(active_first);
    let second = if descending { "k" } else { "S(k)" };
    flip_source(&positions, "flip", &arguments(&positions, "m", second))
}

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn search(source: &str) -> Value {
    serde_json::from_str(&termination_source(source)).unwrap()
}

fn with_measure(source: &str, measure: &str) -> String {
    source.replace("proof flip {\n", &format!("proof flip {{\n    {measure}\n"))
}

fn assert_checked_edit(reply: &Value, members: &[&str]) {
    let group = &reply["groups"][0];
    assert_eq!(group["checked"], false, "{reply}");
    for member in members {
        assert!(
            group["proposal"][member].is_string(),
            "missing proposal for {member}: {}",
            group["error"]
        );
    }
    let edited = reply["edited"].as_str().expect("a complete edited source");
    assert_eq!(group["proposal_source"], edited);
    assert_eq!(reply["edited_checked"], true, "{reply}");
    assert_eq!(check(edited)["checked"], true, "{edited}");
}

#[test]
fn late_sparse_swap_has_a_checked_proposal() {
    let source = swap_source(false, true);
    let reply = search(&source);
    let rows = reply["groups"][0]["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 1, "{reply}");
    let matrix = rows[0]["relations"].as_array().unwrap();
    assert_eq!(matrix.len(), 11);
    for (row, values) in matrix.iter().enumerate() {
        let values = values.as_array().unwrap();
        assert_eq!(values.len(), 11);
        for (col, relation) in values.iter().enumerate() {
            let expected = match (row, col) {
                (9, 10) => "same",
                (10, 9) => "smaller",
                _ => "unknown",
            };
            assert_eq!(relation, expected, "relation ({row}, {col})");
        }
    }
    assert_checked_edit(&reply, &["flip"]);
}

#[test]
fn early_sparse_swap_has_a_checked_proposal() {
    assert_checked_edit(&search(&swap_source(true, true)), &["flip"]);
}

#[test]
fn mutual_sparse_swaps_use_different_positions_in_each_member() {
    let late = order(false);
    let early = order(true);
    let flip = flip_source(&late, "mirror", &arguments(&early, "m", "k"));
    let parameters = parameters(&early);
    let arguments = arguments(&late, "n", "m");
    let source = format!(
        "{flip}spec mirror({parameters}) {{ n = n }}
proof mirror {{
    use flip({arguments})
    close
}}
"
    );
    let handwritten = with_measure(&source, "decreases multiset(n, m)").replace(
        "proof mirror {\n",
        "proof mirror {\n    decreases multiset(n, m) rank 1\n",
    );
    let checked = check(&handwritten);
    assert_eq!(checked["checked"], true, "{checked}");
    let reply = search(&source);
    let rows = reply["groups"][0]["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2, "{reply}");
    assert_checked_edit(&reply, &["flip", "mirror"]);
}

#[test]
fn the_kernel_checks_the_sparse_measure_and_rejects_invalid_edits() {
    let source = swap_source(false, true);
    let missing = check(&source);
    assert_eq!(missing["checked"], false, "{missing}");
    let handwritten = with_measure(&source, "decreases multiset(n, m)");
    let checked = check(&handwritten);
    assert_eq!(checked["checked"], true, "{checked}");
    let bad_collection = with_measure(&source, "decreases multiset(n, m, p1)");
    let same_call = swap_source(false, false);
    for bad in [
        bad_collection,
        with_measure(&same_call, "decreases multiset(n, m)"),
    ] {
        let rejected = check(&bad);
        assert_eq!(rejected["checked"], false, "{rejected}");
        assert!(
            rejected["summary"]
                .as_str()
                .unwrap()
                .contains("does not decrease"),
            "{rejected}"
        );
    }
    let no_descent = search(&same_call);
    assert!(
        no_descent["groups"][0]["proposal"].is_null(),
        "{no_descent}"
    );
    assert!(no_descent["edited"].is_null(), "{no_descent}");
}
