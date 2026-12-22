//! The proposed conditional must close both cases independently.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, scope_source, suggest_source};
use serde_json::{Value, json};

const CHOICE: &str = include_str!("../../examples/choice.caf");
const DOWN: &str = "predicate Done(Int)
spec base(n: Int) { not (0 <= n) implies Done(n) }
postulate base
spec step(n: Int) { Done(n - 1) implies Done(n) }
postulate step
spec down(n: Int) { Done(n) }
proof down {
    decreases n
    use step(n)
    use base(n)
    close
}
";

fn direct() -> String {
    let start = CHOICE.find("    if ").unwrap();
    let end = CHOICE.rfind("    close\n").unwrap();
    format!("{}{}", &CHOICE[..start], &CHOICE[end..])
}

fn discover(source: &str) -> Value {
    let mut calls = 0;
    let text = suggest_source(source, |_| {
        calls += 1;
        Ok(Observation {
            output: "unsat\n".into(),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    let reply: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(calls, 1, "{reply}");
    assert_eq!(reply["status"], "open", "{reply}");
    if let Some(proposal) = reply["proposal"].as_str() {
        let answer: Value = serde_json::from_str(&check_source(proposal)).unwrap();
        assert_eq!(answer["status"], "checked", "{proposal}\n{answer}");
    }
    reply
}

#[test]
fn a_disjunction_can_require_distinct_decreases() {
    let reply = discover(&direct());
    assert_eq!(reply["proposal"], CHOICE, "{reply}");
    let page = &reply["cases"][0];
    assert_eq!(page["checked"], false);
    assert_eq!(page["name"], "Direct");
    assert_eq!(page["lines"][0], "if f(n) < n {");
    assert_eq!(page["preview_effects"], json!([]));
    for (name, call) in [("if", "use go(f(n))"), ("else", "use go(g(n))")] {
        let scope: Value =
            serde_json::from_str(&scope_source(CHOICE, CHOICE.find(call).unwrap())).unwrap();
        assert_eq!(scope["path"], json!([name]));
        assert!(scope["error"].is_null());
    }
}

#[test]
fn a_successful_first_arm_cannot_authorize_the_other_call() {
    for bad in [
        direct().replace("    use choice(n)\n", ""),
        direct().replace("g(n) < n }", "n < g(n) }"),
        direct().replace("    use step(n)\n", ""),
    ] {
        let reply = discover(&bad);
        assert!(reply["proposal"].is_null(), "{reply}");
        assert_eq!(reply["cases"][0]["lines"], json!([]));
    }
}

#[test]
fn generated_floor_omits_an_empty_else_but_checks_it() {
    let reply = discover(DOWN);
    let proof = reply["proposal"].as_str().expect("automatic split");
    assert!(proof.contains("if 0 <= n {"));
    assert!(proof.contains("close 0 <= n and n - 1 < n"));
    assert!(proof.contains("use down(n - 1)"));
    assert!(!proof.contains("else"));
    assert_eq!(proof.matches("    close\n").count(), 1);
    assert!(discover(&DOWN.replace("    use base(n)\n", ""))["proposal"].is_null());
}

#[test]
fn source_around_the_insertion_is_unchanged() {
    let expected = CHOICE
        .replace("use step(n)", "use step(n)\n    close 0 <= n // λ\n    .")
        .replace('\n', "\r\n");
    let input = direct()
        .replace("use step(n)", "use step(n)\n    close 0 <= n // λ\n    .")
        .replace('\n', "\r\n");
    let reply = discover(&input);
    assert_eq!(reply["proposal"], expected, "{reply}");
    let incomplete = discover(&direct().replace("    close\n", ""));
    assert_eq!(incomplete["proposal"], CHOICE);
    assert_eq!(
        incomplete["cases"][0]["lines"]
            .as_array()
            .unwrap()
            .last()
            .unwrap(),
        "close"
    );
}

#[test]
fn a_final_split_cannot_skip_an_earlier_failed_statement() {
    let reply = discover(&direct().replace("    close\n", "    close false\n    close\n"));
    assert_eq!(reply["cases"][0]["check_index"], 0);
    assert!(reply["proposal"].is_null());
}

#[test]
fn a_subsequent_spec_can_rely_on_the_complete_proposal_only() {
    let suffix = "\nspec later(n: Int) { 0 <= n implies P(n) }\nproof later {\n    use go(n)\n    close\n}\n";
    let reply = discover(&(direct() + suffix));
    assert_eq!(reply["proposal"], format!("{CHOICE}{suffix}"));
    assert_eq!(reply["cases"][1]["dependencies"], json!(["go"]));
    assert_eq!(reply["cases"][1]["checked"], false);
}

#[test]
fn arithmetic_after_a_call_stays_in_the_generated_arm() {
    let input = "function cost(Int) -> Int
spec step(n: Int) { cost(n) <= cost(n - 1) + 1 }
postulate step
spec base(n: Int) { not (0 <= n) implies cost(n) <= n }
postulate base
spec cheap(n: Int) { cost(n) <= n }
proof cheap {
    decreases n
    use step(n)
    use base(n)
    close
}";
    let reply = discover(input);
    let proof = reply["proposal"].as_str().expect("split arithmetic proof");
    assert_eq!(reply["cases"][0]["arithmetic_origin"]["kind"], "source");
    let (prefix, after) = proof.split_once("use cheap(n - 1)").unwrap();
    assert!(prefix.contains("if 0 <= n {"));
    assert!(prefix.contains("close 0 <= n and n - 1 < n"));
    assert!(after.contains("@3"));
    assert!(after.contains("@goal"));
}
