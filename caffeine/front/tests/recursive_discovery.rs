use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::{Value, json};

const SWAP: &str = include_str!("../../examples/swap.caf");
const TREES: &str = include_str!("../../examples/mutual.caf");

// Even a forged success has to pass the same source replay as a real run.
fn inspect(source: &str, events: &[&str]) -> Value {
    let output = suggest_source(source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            assertions: vec!["[]".into(); 3],
            events: events.iter().map(|s| s.to_string()).collect(),
            ..Observation::default()
        })
    });
    let reply: Value = serde_json::from_str(&output).unwrap();
    assert_eq!(reply["checked"], false, "{reply}");
    if let Some(edit) = reply["proposal"].as_str() {
        let replay: Value = serde_json::from_str(&check_source(edit)).unwrap();
        assert_eq!(replay["checked"], true, "{replay}");
    }
    reply
}

#[test]
fn swap_uses_only_the_needed_permutation_and_an_observed_step() {
    let source = SWAP.replace(
        "            use countdown(m, k)\n            use turn(k, m)\n",
        "",
    );
    let reply = inspect(&source, &["requested (turn k m)"]);
    let case = &reply["cases"][1];
    let smt = case["smt"].as_str().unwrap();
    assert!(smt.contains("(assert (finishes m k))"));
    assert!(!smt.contains(":qid countdown"));
    assert_eq!(
        case["lines"],
        json!(["use countdown(m, k)", "use turn(k, m)"])
    );
    assert_eq!(reply["proposal"], SWAP);
    let blocked = inspect(
        &source.replace("decreases multiset(n, m)", "decreases n"),
        &["requested (turn k m)"],
    );
    assert!(blocked["proposal"].is_null());
    assert!(
        !blocked["cases"][1]["smt"]
            .as_str()
            .unwrap()
            .contains("(assert (finishes m k))")
    );
}

#[test]
fn reconstruct_either_cross_edge_and_the_self_edge_without_a_general_offer() {
    for line in [
        "use forestIdentity(f)",
        "use treeIdentity(t)",
        "use forestIdentity(r)",
    ] {
        let reply = inspect(&TREES.replace(line, ""), &[]);
        let page = reply["cases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|p| p["lines"] == json!([line]))
            .unwrap();
        assert!(
            page["origins"]
                .as_array()
                .unwrap()
                .contains(&json!(format!("Structural candidate · {line}")))
        );
        assert!(reply["proposal"].is_string());
    }
}

#[test]
fn restore_two_calls_in_one_arm_and_discard_unneeded_candidates() {
    let src = TREES
        .replace("use treeIdentity(t)", "")
        .replace("use forestIdentity(r)", "");
    let reply = inspect(&src, &[]);
    let proof = reply["proposal"].as_str().unwrap();
    for call in ["use treeIdentity(t)", "use forestIdentity(r)"] {
        assert_eq!(proof.matches(call).count(), 1);
    }
}

const PEER: &str = "data N = Z | S(N)
predicate P(N)
spec base { P(Z) }
postulate base
spec a(n: N) { P(n) }
proof a {
    decreases n
    allow b
    close
}
spec b(n: N) { P(n) }
proof b {
    decreases n
    cases n {
        Z {
            use base
            close
        }
        S(k) {
            use a(k)
            close
        }
    }
}";

#[test]
fn a_peer_needs_a_checked_phase_drop_to_keep_the_same_argument() {
    let source = PEER
        .replace(
            "spec base",
            "spec step(k: N) { P(k) implies P(S(k)) }\npostulate step\nspec base",
        )
        .replace("use a(k)", "use a(k)\n            use step(k)");
    let blocked = inspect(&source, &["requested (b n)"]);
    let query = blocked["cases"][0]["smt"].as_str().unwrap();
    assert!(!query.contains(":qid b") && !query.contains("(assert (P n))"));
    assert!(blocked["proposal"].is_null());
    let ranked = source.replacen("decreases n", "decreases n rank 1", 1);
    let accepted = inspect(&ranked, &[]);
    assert_eq!(accepted["cases"][0]["lines"], json!(["use b(n)"]));
    assert!(accepted["proposal"].is_string());
}

#[test]
fn a_child_hypothesis_keeps_its_precondition() {
    let source = "data N = Z | S(N)
predicate P(N)
predicate Q(N)
spec a(n: N) { Q(n) implies P(n) }
proof a {
    decreases n
    cases n {
        Z { close }
        S(k) { close }
    }
}";
    let reply = inspect(source, &["requested (a k)"]);
    let query = reply["cases"][1]["smt"].as_str().unwrap();
    assert!(query.contains("(assert (=> (Q k) (P k)))"), "{query}");
    assert!(reply["proposal"].is_null());
}

#[test]
fn one_arm_edit_does_not_shift_the_next_candidate_or_its_existing_rows() {
    let source = SWAP
        .replace("use stop(m)\n            close", "use stop(m)")
        .replace("            use countdown(m, k)\n", "");
    let reply = inspect(&source, &[]);
    assert_eq!(reply["cases"][0]["lines"], json!(["close"]));
    assert_eq!(reply["cases"][1]["lines"], json!(["use countdown(m, k)"]));
    assert!(reply["proposal"].is_string());
}

#[test]
fn a_bounded_search_reports_omitted_trials_and_never_claims_completion() {
    let source = "data N = Z | S(N)
predicate P(N,N,N,N)
spec a(n: N, j: N, k: N, l: N) { P(n,j,k,l) }
proof a {
    decreases n
    cases n {
        Z { close }
        S(i) { close }
    }
}";
    let reply = inspect(source, &[]);
    let case = &reply["cases"][1];
    let calls = case["origins"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|origin| origin.as_str().unwrap().starts_with("Structural candidate"))
        .count();
    assert_eq!(calls, 24);
    assert!(case["warnings"].to_string().contains("24 trials"));
    assert!(reply["proposal"].is_null());
}

#[test]
fn a_local_premise_is_never_reported_as_a_recursive_candidate() {
    let source = PEER.replace(
        "spec a(n: N) { P(n) }",
        "spec a(n: N) {\n    b: forall i: N. P(i)\n    show P(n)\n}",
    );
    let reply = inspect(&source, &[]);
    let case = &reply["cases"][0];
    assert!(
        case["origins"]
            .as_array()
            .unwrap()
            .contains(&json!("Premise b"))
    );
    assert!(!case["origins"].to_string().contains("Structural candidate"));
}

#[test]
fn measured_induction_can_recover_a_missing_peer_call() {
    let source = TREES
        .replace("cases t {", "allow forestIdentity\n    induction t {")
        .replace("use forestIdentity(f)", "");
    let reply = inspect(&source, &[]);
    let page = &reply["cases"][1];
    assert_eq!(page["lines"], json!(["use forestIdentity(f)"]));
    assert!(
        !page["smt"]
            .as_str()
            .unwrap()
            .contains(":qid forestIdentity")
    );
    assert!(reply["proposal"].is_string());
}
