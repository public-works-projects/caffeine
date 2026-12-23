//! FW-EVAL. A solver verdict never justifies word arithmetic.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::Value;

const SOURCE: &str = include_str!("../../examples/word.open.caf");

fn suggest(text: &str, answer: &str) -> Value {
    let reply = suggest_source(text, |_| {
        Ok(Observation {
            output: format!("{answer}\n"),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    let reply: Value = serde_json::from_str(&reply).unwrap();
    assert_eq!(reply["checked"], false, "{reply}");
    reply
}

#[test]
fn proposes_and_rechecks_exact_inverse_without_solver_evidence() {
    let reply = suggest(SOURCE, "unknown");
    let proposal = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{reply}"));
    assert_eq!(proposal, include_str!("../../examples/word.caf"));
    assert_eq!(reply["cases"][0]["arithmetic_origin"]["kind"], "source");
    let checked: Value = serde_json::from_str(&check_source(proposal)).unwrap();
    assert_eq!(checked["checked"], true);
}

#[test]
fn forged_unsat_cannot_hide_a_different_subtrahend() {
    let bad = SOURCE.replace(")), word(8, 1)", ")), word(8, 2)");
    assert_ne!(bad, SOURCE);
    let reply = suggest(&bad, "unsat");
    assert!(!reply["proposal"].is_string(), "{reply}");
}

#[test]
fn overflow_changes_with_the_chosen_signedness() {
    for test in ["wordUaddo", "not wordSaddo"] {
        let text =
            format!("spec wrap {{ {test}(word(8, 255), word(8, 1)) }}\nproof wrap {{ close }}");
        let reply = suggest(&text, "unknown");
        let proposal = reply["proposal"]
            .as_str()
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(proposal.contains(" by word"));
        let checked: Value = serde_json::from_str(&check_source(proposal)).unwrap();
        assert_eq!(checked["checked"], true);
    }
}

#[test]
fn opaque_arithmetic_does_not_publish_impossible_assignments() {
    for (text, reason) in [
        (SOURCE, "by word"),
        (
            include_str!("../../examples/real_square.open.caf"),
            "Real arithmetic",
        ),
    ] {
        let checked: Value = serde_json::from_str(&check_source(text)).unwrap();
        assert_eq!(checked["status"], "open");
        assert_eq!(checked["error"]["assignment"], Value::Null);
        assert!(
            checked["error"]["message"]
                .as_str()
                .unwrap()
                .contains(reason),
            "{checked}"
        );
    }
}
