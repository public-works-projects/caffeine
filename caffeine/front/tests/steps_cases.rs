#![forbid(unsafe_code)]
//! Several cases for one goal: how the finder writes them, and how it goes
//! on from a block of the author's that is not finished.
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::Value;

/// Letters, then rules `name: formula`, then the start of a proof of F.
fn source(rules: &[&str], body: &str) -> String {
    let mut text = "predicate A predicate B predicate C predicate F\n".to_owned();
    let mut names = vec![];
    for rule in rules {
        let (name, says) = rule.split_once(": ").unwrap();
        text += &format!("postulate spec {name} {{ {says} }}\n");
        names.push(name);
    }
    let names = names.join(", ");
    text + &format!("spec goal {{ F }}\nproof goal {{\nallow {names}\n{body}close\n}}\n")
}

/// The checked proof after its `allow` line, with single spaces.
fn proof(rules: &[&str], body: &str) -> String {
    let source = source(rules, body);
    let raw = suggest_steps_source(&source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    let text = reply["proposal"].as_str();
    let text = text.unwrap_or_else(|| panic!("{reply}"));
    let checked: Value = serde_json::from_str(&check_source(text, 0)).unwrap();
    assert_eq!(checked["checked"], true, "{text}");
    let start = source.find("allow").unwrap();
    let (_, text) = text[start..].split_once('\n').unwrap();
    let words: Vec<_> = text.split_whitespace().collect();
    words.join(" ").strip_suffix(" close }").unwrap().to_owned()
}

const ORDERED: [&str; 3] = [
    "a: A implies F",
    "b: (not A and B) implies F",
    "c: (not A and not B) implies F",
];

#[test]
fn cases_in_order_make_one_flat_list() {
    // F is what the first case gives, so the second may take A for false.
    assert_eq!(
        proof(&ORDERED, ""),
        "F by cases { A { F by a } B { F by b } else { F by c } }"
    );
}

#[test]
fn a_case_says_else_where_a_line_on_the_way_needs_the_denial() {
    let rules = [
        "a: A implies F",
        "b: (not A and B) implies C",
        "bc: (B and C) implies F",
        "c: (not A and not B) implies F",
    ];
    let new = proof(&rules, "");
    assert!(new.contains("else B { C by b"), "{new}");
    assert!(new.contains(" else { F by c }"), "{new}");
}

#[test]
fn conditions_that_leave_nothing_out_are_the_cases() {
    let rules = [
        "ab: A or B",
        "bc: B or C",
        "ac: A or C",
        "x: (A and B) implies F",
        "y: (B and C) implies F",
        "z: (A and C) implies F",
    ];
    let new = proof(&rules, "");
    let block = "F by cases { A and B { F by x } B and C { F by y } A and C { F by z } }";
    assert!(new.ends_with(block), "{new}");
}

#[test]
fn an_empty_case_is_filled_where_it_stands() {
    for (cut, whole) in [
        (
            "F by cases { A { F by a } B { } else { F by c } }",
            "F by cases { A { F by a } B { F by b } else { F by c } }",
        ),
        (
            "F by cases { A { F by a } else B { } else { } }",
            "F by cases { A { F by a } else B { F by b } else { F by c } }",
        ),
        (
            "F by cases { A { F by a } else { B { } else { F by c } } }",
            "F by cases { A { F by a } else { B { F by b } else { F by c } } }",
        ),
        (
            "F by if A { F by a } else { F by cases { B { } else { F by c } } }",
            "F by if A { F by a } else { F by cases { B { F by b } else { F by c } } }",
        ),
    ] {
        assert_eq!(proof(&ORDERED, &format!("{cut}\n")), whole);
    }
}

#[test]
fn a_case_that_ends_in_an_earlier_one_is_finished() {
    let rules = ["ab: A or B", "a: A implies F", "ba: B implies A"];
    let cut = "A or B by ab\nF by cases {\nA { }\nB { A by ba }\n}\n";
    let new = proof(&rules, cut);
    assert_eq!(
        new,
        "A or B by ab F by cases { A { F by a } B { A by ba } }"
    );
}

#[test]
fn a_finished_split_inside_an_arm_is_closed_by_its_or() {
    let rules = [
        "a: (A and B) implies F",
        "b: (A and not B) implies F",
        "c: not A implies F",
    ];
    let new = proof(&rules, "if A {\nif B { F by a } else { }\n}\n");
    let arm = "if A { if B { F by a } else { F by b } F by B or not B }";
    assert!(new.starts_with(arm), "{new}");
}
