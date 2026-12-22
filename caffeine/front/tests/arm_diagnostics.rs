#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::{Value, json};

const MIXED: &str = "data Mode = A | B | C | D
spec select(x: Mode) { show x = B }
proof select {
    match x {
        D {
            close
        }
        B {
            close
        }
        A {
            close
        }
        C {
        }
    }
}";

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn suggest(source: &str) -> Value {
    serde_json::from_str(&suggest_source(source, |_| {
        Ok(Observation {
            output: "sat\n".into(),
            ..Observation::default()
        })
    }))
    .unwrap()
}

#[test]
fn both_apis_keep_the_first_failure_and_other_open_arms_in_source_order() {
    let checked = check(MIXED);
    let suggested = suggest(MIXED);
    assert_eq!(checked["status"], "open", "{checked}");
    assert_eq!(suggested["status"], "open", "{suggested}");
    assert_eq!(suggested["error"], Value::Null);
    assert!(suggested["proposal"].is_null());
    let success = suggested["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|arm| arm["name"] == "B")
        .expect("checked arm remains visible");
    assert_eq!(success["checked"], true);
    let diagnostic = &checked["error"];
    assert_eq!(suggested["diagnostic"], *diagnostic);
    assert_eq!(diagnostic["theorem"], "select");
    assert_eq!(diagnostic["case"], "D");
    assert_eq!(diagnostic["line"], 6);
    assert_eq!(diagnostic["column"], 13);
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("case D: open goal:")
    );
    assert!(diagnostic["assignment"]["values"].is_array());

    let others = diagnostic["other_arms"].as_array().unwrap();
    assert_eq!(others.len(), 2);
    assert_eq!(others[0]["case"], "A");
    assert_eq!(others[0]["line"], 12);
    assert_eq!(others[0]["column"], 13);
    assert!(
        others[0]["message"]
            .as_str()
            .unwrap()
            .contains("case A: open goal:")
    );
    assert!(others[0]["assignment"]["values"].is_array());
    assert_ne!(others[0]["assignment"], diagnostic["assignment"]);
    assert_eq!(others[1]["case"], "C");
    assert_eq!(others[1]["line"], 15);
    assert_eq!(others[1]["column"], 9);
    assert!(
        others[1]["message"]
            .as_str()
            .unwrap()
            .contains("missing close")
    );
    assert!(others[1]["assignment"].is_null());
}

#[test]
fn a_later_invalid_arm_supersedes_the_open_arm_diagnostics() {
    let source = MIXED.replace("C {\n", "C {\n            use missing\n");
    let checked = check(&source);
    let suggested = suggest(&source);
    for (reply, diagnostic) in [(&checked, "error"), (&suggested, "diagnostic")] {
        assert_eq!(reply["status"], "input-error", "{reply}");
        assert_eq!(reply["checked"], false);
        assert_eq!(reply[diagnostic]["line"], 15);
        assert!(
            reply[diagnostic]["message"]
                .as_str()
                .unwrap()
                .contains("case C: unknown fact 'missing'")
        );
        assert!(reply[diagnostic].get("other_arms").is_none());
    }
    assert_eq!(suggested["diagnostic"], checked["error"]);
}

#[test]
fn a_direct_open_proof_has_an_empty_list_of_other_arms() {
    let source = "spec direct { show false }\nproof direct { close }";
    let checked = check(source);
    let suggested = suggest(source);
    assert_eq!(checked["status"], "open", "{checked}");
    assert_eq!(checked["error"]["case"], Value::Null);
    assert_eq!(checked["error"]["other_arms"], json!([]));
    assert_eq!(suggested["diagnostic"], checked["error"]);
}
