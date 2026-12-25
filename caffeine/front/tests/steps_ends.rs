#![forbid(unsafe_code)]
//! What the finder does at the edges: rules that clash with themselves,
//! blocks that rest on blocks, files with more than one open proof.
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::Value;

fn reply(source: &str) -> Value {
    answered(source, "unsat\n")
}

fn answered(source: &str, output: &str) -> Value {
    let raw = suggest_steps_source(source, |_| {
        Ok(Observation {
            output: output.into(),
            ..Default::default()
        })
    });
    serde_json::from_str(&raw).unwrap()
}

/// Letters, rules `r0`, `r1` and so on, and a goal.
fn source(rules: &[&str], goal: &str, body: &str) -> String {
    let mut text = String::new();
    for letter in ["A", "B", "C", "D", "E", "G", "H", "K"] {
        text += &format!("predicate {letter}\n");
    }
    let mut names = vec![];
    for (i, rule) in rules.iter().enumerate() {
        text += &format!("postulate spec r{i} {{ {rule} }}\n");
        names.push(format!("r{i}"));
    }
    let names = names.join(", ");
    text + &format!(
        "spec goal {{ {goal} }}\nproof goal {{\n    allow {names}\n{body}    close\n}}\n"
    )
}

/// The checked proof after its `allow` line, with single spaces.
fn proof(rules: &[&str], goal: &str, body: &str) -> String {
    let source = source(rules, goal, body);
    let reply = reply(&source);
    let text = reply["proposal"].as_str();
    let text = text.unwrap_or_else(|| panic!("{reply}"));
    let checked: Value = serde_json::from_str(&check_source(text, 0)).unwrap();
    assert_eq!(checked["checked"], true, "{text}");
    assert_eq!(reply["explained"], true, "{text}");
    let start = source.find("allow").unwrap();
    let (_, text) = text[start..].split_once('\n').unwrap();
    let words: Vec<_> = text.split_whitespace().collect();
    words.join(" ").strip_suffix(" close }").unwrap().to_owned()
}

#[test]
fn a_rule_that_denies_itself_is_the_whole_proof() {
    assert_eq!(proof(&["(not C iff C) and C"], "false", ""), "false by r0");
}

#[test]
fn a_block_may_rest_on_what_an_earlier_block_gave() {
    let rules = [
        "A or B",
        "A implies C",
        "B implies C",
        "D or E",
        "D implies G",
        "E implies G",
        "H or K",
        "H implies C",
        "K implies G",
    ];
    // Each of the two could be had again from the third block.
    assert!(reply(&source(&rules, "C and G", ""))["proposal"].is_string());
}

#[test]
fn a_look_from_inside_a_case_keeps_the_outer_facts_apart() {
    let rules = ["(not D or not G or E) iff G", "E implies not G"];
    let reply = answered(&source(&rules, "not A", ""), "sat\n");
    assert!(reply["proposal"].is_null());
    assert!(reply["error"].is_string());
}

#[test]
fn each_open_proof_is_judged_by_itself() {
    let first = source(&["A"], "A", "");
    for second in [
        "spec other { A }\nproof other {\n    allow r0\n    close\n}\n",
        "spec other { A }\nproof other {\n    allow r9\n    close\n}\n",
        "spec other { B }\nproof other {\n    B by A\n    close\n}\n",
        "spec other { B }\n",
    ] {
        let reply = reply(&format!("{first}{second}"));
        let text = reply["proposal"].as_str().unwrap();
        assert!(text.contains("allow r0\n    A by r0\n    close"), "{text}");
        assert!(text.ends_with(second), "{text}");
    }
}
