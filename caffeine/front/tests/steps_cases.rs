#![forbid(unsafe_code)]
//! Several cases for one goal: how the finder writes them, and how it goes
//! on from a block of the author's that is not finished.
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
use serde_json::Value;

/// Letters, then rules `name: formula`, then the start of a proof of F.
fn source(rules: &[&str], body: &str) -> String {
    let mut text =
        "predicate A predicate B predicate C predicate D predicate G predicate F\n".to_owned();
    let mut names = vec![];
    for rule in rules {
        let (name, says) = rule.split_once(": ").unwrap();
        text += &format!("postulate spec {name} {{ {says} }}\n");
        names.push(name);
    }
    let names = names.join(", ");
    text + &format!("spec goal {{ F }}\nproof goal {{\nallow {names}\n{body}close\n}}\n")
}

fn reply(source: &str) -> Value {
    let raw = suggest_steps_source(source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            ..Default::default()
        })
    });
    serde_json::from_str(&raw).unwrap()
}

/// The checked proof after its `allow` line, with single spaces.
fn proof(rules: &[&str], body: &str) -> String {
    let source = source(rules, body);
    let reply = reply(&source);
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
        "cases { A { F by a } B { F by b } else { F by c } }"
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
    let block = "cases { A and B { F by x } B and C { F by y } A and C { F by z } }";
    assert!(new.ends_with(block), "{new}");
}

#[test]
fn an_empty_case_is_filled_where_it_stands() {
    for (cut, whole) in [
        (
            "cases { A { F by a } B { } else { F by c } }",
            "cases { A { F by a } B { F by b } else { F by c } }",
        ),
        // The second case rests on the first, so it is refused for now.
        (
            "cases { A { } B { F by b } else { F by c } }",
            "cases { A { F by a } B { F by b } else { F by c } }",
        ),
        (
            "cases { A { F by a } else B { } else { } }",
            "cases { A { F by a } else B { F by b } else { F by c } }",
        ),
        (
            "cases { A { F by a } else { cases { B { } else { F by c } } } }",
            "cases { A { F by a } else { cases { B { F by b } else { F by c } } } }",
        ),
        (
            "if A { F by a } else { cases { B { } else { F by c } } }",
            "if A { F by a } else { cases { B { F by b } else { F by c } } }",
        ),
    ] {
        assert_eq!(proof(&ORDERED, &format!("{cut}\n")), whole);
    }
}

#[test]
fn what_the_cases_share_already_is_gone_on_from() {
    let rules = ["ab: A or B", "a: A implies F", "ba: B implies A"];
    let cut = "A or B by ab\ncases {\nA { }\nB { A by ba }\n}\n";
    let new = proof(&rules, cut);
    assert_eq!(
        new,
        "A or B by ab cases { A { } B { A by ba } } A implies F by a F by A"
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
    let arm = "if A { if B { F by a } else { F by b } }";
    assert!(new.starts_with(arm), "{new}");
}

#[test]
fn a_case_that_the_author_left_out_is_added() {
    let known = "A or B or C by abc\n";
    let rules = [
        "abc: A or B or C",
        "a: A implies F",
        "b: B implies F",
        "c: C implies F",
    ];
    let new = proof(
        &rules,
        &format!("{known}cases {{\nA {{ F by a }}\nC {{ F by c }}\n}}\n"),
    );
    let block = "cases { A { F by a } C { F by c } B { F by b } }";
    assert!(new.ends_with(block), "{new}");
    // Two of them, and an unfinished one.
    let new = proof(&rules, &format!("{known}cases {{\nA {{ }}\n}}\n"));
    for case in ["A { F by a }", "B { F by b }", "C { F by c }"] {
        assert!(new.contains(case), "{new}");
    }
}

#[test]
fn what_no_name_covers_is_an_else() {
    for (cut, whole) in [
        (
            "cases { A { F by a } }",
            "cases { A { F by a } B { F by b } else { F by c } }",
        ),
        (
            "cases { A { F by a } B { F by b } }",
            "cases { A { F by a } B { F by b } else { F by c } }",
        ),
        (
            "cases { A { F by a } else { cases { B { F by b } } } }",
            "cases { A { F by a } else { cases { B { F by b } else { F by c } } } }",
        ),
    ] {
        assert_eq!(proof(&ORDERED, &format!("{cut}\n")), whole);
    }
}

/// Eight rules, one for each answer to A, B and C.
fn octants() -> Vec<String> {
    let signs = ["", "not "];
    let mut rules = vec![];
    for a in signs {
        for b in signs {
            for c in signs {
                let name = format!("r{}", rules.len());
                rules.push(format!("{name}: ({a}A and {b}B and {c}C) implies F"));
            }
        }
    }
    rules
}

#[test]
fn the_case_beside_an_open_assume_is_covered_outside_it() {
    let rules = octants();
    let rules: Vec<_> = rules.iter().map(String::as_str).collect();
    let body = "not F implies (not A implies (not B implies not C)) by r6\n\
        assume not F\nassume not A\n";
    let new = proof(&rules, body);
    assert!(new.contains("assume not A if B {"), "{new}");
    let whole = "F by not A or (A and B and C) or (A and B and not C) \
        or (A and not B and C) or (A and not B and not C)";
    assert!(new.ends_with(whole), "{new}");
}

#[test]
fn an_assume_that_nothing_discharges_is_named() {
    // Under A the goal needs a block, which would stand under `not A`.
    let mut rules = vec!["n: not A implies F".to_owned(), "g: G implies F".to_owned()];
    for rule in octants() {
        let (name, says) = rule.split_once(": ").unwrap();
        let says = says
            .replace('C', "D")
            .replace('B', "C")
            .replace("A and", "B and");
        rules.push(format!("{name}: A implies ({})", says.replace('F', "G")));
    }
    let rules: Vec<_> = rules.iter().map(String::as_str).collect();
    let page = "not A implies F by n\nassume not A\n";
    let reply = reply(&source(&rules, page));
    assert!(reply["proposal"].is_null(), "{}", reply["proposal"]);
    let told = reply["error"].as_str().unwrap();
    assert!(told.contains("leaves the case A open"), "{told}");
}

#[test]
fn a_plain_yes_or_no_is_an_if() {
    let arms = ["a: A implies F", "n: not A implies F"];
    let whole = proof(&arms, "");
    assert_eq!(whole, "if A { F by a } else { F by n }");
    for or in ["A or not A", "not A or A"] {
        let or = format!("split: {or}");
        let new = proof(&[&or, arms[0], arms[1]], "");
        assert!(new.contains("if ") && !new.contains("cases"), "{new}");
    }
}

#[test]
fn a_permission_that_a_written_case_uses_is_not_unused() {
    let rules = [&ORDERED[..], &["d: D implies F"]].concat();
    let page = "cases {\nA { F by a }\nB { F by b }\n}\n";
    let reply = reply(&source(&rules, page));
    let text = reply["proposal"].as_str().unwrap();
    assert!(text.contains("else { F by c }"), "{text}");
    let unused = reply["cases"][0]["unused_allows"].as_array().unwrap();
    let unused: Vec<_> = unused.iter().map(|row| &row["name"]).collect();
    assert_eq!(unused, ["d"]);
}
