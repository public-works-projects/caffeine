#![forbid(unsafe_code)]
//! Half-written proofs: what is on the page stays, and only what is
//! missing is added, in the arm or at the end where it is missing.
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::{Value, json};

const RULES: &str = "predicate A predicate B predicate C predicate F
postulate spec either { A or B }
postulate spec left { A implies F }
postulate spec mid { B implies C }
postulate spec right { C implies F }
spec goal { F }
proof goal {
    allow either, left, mid, right
";

fn run(body: &str) -> (String, Value) {
    let source = format!("{RULES}{body}}}\n");
    let raw = suggest_steps_source(&source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    if let Some(proposal) = reply["proposal"].as_str() {
        let at = |key: &str| reply["edit"][key].as_u64().unwrap() as usize;
        let mut edited = source.clone();
        edited.replace_range(
            at("start")..at("end"),
            reply["edit"]["text"].as_str().unwrap(),
        );
        assert_eq!(edited, proposal);
        let checked: Value = serde_json::from_str(&check_source(proposal, 0)).unwrap();
        assert_eq!(checked["checked"], true, "{proposal}");
    }
    (source, reply)
}

/// The whole proof after the edit, without its first lines.
fn body(reply: &Value) -> &str {
    let proposal = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{reply}"));
    let body = proposal.strip_prefix(RULES).unwrap();
    body.strip_suffix("}\n").unwrap()
}

#[test]
fn an_empty_arm_is_filled_where_it_stands() {
    let (_, reply) = run("    A or B by either
    if A {
        F by left
    }
    if B {
    }
    F by A or B
    close
");
    assert_eq!(
        body(&reply),
        "    A or B by either
    if A {
        F by left
    }
    if B {
        C by mid
        F by right
    }
    F by A or B
    close
"
    );
    assert_eq!(
        reply["cases"][0]["lines"],
        json!(["C by mid", "F by right"])
    );
    assert_eq!(reply["explained"], true);
}

#[test]
fn one_edit_fills_two_arms_and_the_end() {
    let (_, reply) = run("    A or B by either
    if A {
    }
    // Now the other one.
    if B {
        C by mid
    }
    close
");
    assert_eq!(
        body(&reply),
        "    A or B by either
    if A {
        F by left
    }
    // Now the other one.
    if B {
        C by mid
        F by right
    }
    F by A or B
    close
"
    );
    let edit = &reply["edit"];
    assert!(edit["start"].as_u64() < edit["end"].as_u64());
    // The kept lines between the two places are not reported as new.
    assert_eq!(
        reply["cases"][0]["lines"],
        json!(["F by left", "F by right", "F by A or B"])
    );
}

#[test]
fn a_finished_block_is_used_and_not_repeated() {
    let (_, reply) = run("    A or B by either
    if B {
        C by mid
        F by right
    }
    close
");
    let new = body(&reply);
    assert_eq!(new.matches("by mid").count(), 1, "{new}");
    assert_eq!(new.matches("by right").count(), 1, "{new}");
}

#[test]
fn an_arm_that_cannot_be_filled_leaves_the_page_alone() {
    let (_, reply) = run("    if not B {
    }
    if C {
    }
    F by C
    close
");
    assert!(reply["proposal"].is_null());
    assert!(reply["edit"].is_null());
    assert_eq!(reply["lines"], json!([]));
    assert!(reply["error"].as_str().unwrap().len() > 10, "{reply}");
}

#[test]
fn a_refused_line_that_follows_no_block_is_the_authors_to_mend() {
    let (_, reply) = run("    F by right
    close
");
    assert_eq!(reply["can_suggest"], false);
    assert_eq!(reply["cases"], json!([]));
}
