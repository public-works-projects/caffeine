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
    assert_eq!(
        proof(&rules, "C and G", ""),
        "A or B by r0 D or E by r3 \
         cases { A { C by r1 } B { C by r2 } } \
         cases { D { G by r4 } E { G by r5 } }"
    );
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

#[test]
fn one_or_leads_to_the_next() {
    let rules = [
        "A or B",
        "A implies (C or D)",
        "B implies (C or D)",
        "C implies G",
        "D implies G",
    ];
    assert_eq!(
        proof(&rules, "G", ""),
        "A or B by r0 cases { A { C or D by r1 } B { C or D by r2 } } \
         cases { C { G by r3 } D { G by r4 } }"
    );
}

#[test]
fn a_yes_or_no_comes_before_refuting_one_side() {
    assert_eq!(
        proof(&["D iff not A", "D implies A"], "A", ""),
        "D iff not A by r0 if D { A by r1 } else { A by not D }"
    );
}

#[test]
fn a_part_with_cases_does_not_stand_under_the_part_before() {
    let rules = ["(C or D) implies A", "(C and A) implies D"];
    let text = proof(
        &rules,
        "(not A implies not D) and (not D implies not C)",
        "",
    );
    assert!(
        text.contains("if not A { not D by not A } assume not D"),
        "{text}"
    );
}

#[test]
fn a_rule_is_read_without_what_is_true_by_form() {
    let rules = ["(not B and D) iff (C or not C)"];
    let text = proof(&rules, "not (B iff D)", "");
    assert!(text.contains("not B and D by r0"), "{text}");
}

#[test]
fn sixteen_rules_over_four_letters_are_all_used() {
    let mut rules = vec![];
    for i in 0..16 {
        let side = |bit: usize, letter: &str| match i >> bit & 1 {
            1 => format!("not {letter}"),
            _ => letter.to_owned(),
        };
        let sides = [side(3, "A"), side(2, "B"), side(1, "C"), side(0, "D")];
        rules.push(format!("({}) implies G", sides.join(" and ")));
    }
    let rules: Vec<_> = rules.iter().map(String::as_str).collect();
    let text = proof(&rules, "G", "");
    assert!(
        (0..16).all(|i| text.contains(&format!("G by r{i} "))),
        "{text}"
    );
}

#[test]
fn an_empty_case_of_the_author_is_filled_and_used() {
    let rules = ["not (B and C)", "not (C and not B)"];
    proof(&rules, "not C", "    if B {\n    }\n");
}

const TERMS: &str = "sort T\nfunction f(T) -> T\npredicate P(T)\n";

fn asked(rule: &str, goal: &str, events: &[&str]) -> String {
    let source =
        format!("{TERMS}postulate spec {rule}\nspec goal{goal}\nproof goal {{\nclose\n}}\n")
            .replace("proof goal {", "proof goal {\nallow r");
    let raw = suggest_steps_source(&source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            events: events.iter().map(ToString::to_string).collect(),
            ..Default::default()
        })
    });
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(reply["explained"], true, "{reply}");
    reply["proposal"].as_str().unwrap().to_owned()
}

#[test]
fn a_one_to_one_function_is_used_twice() {
    // Z3 makes an inverse of its own and asks for single terms.
    let text = asked(
        "r(x: T, y: T) { f(x) = f(y) implies x = y }",
        "(a: T, b: T) { f(f(a)) = f(f(b)) implies a = b }",
        &[
            "requested (anonymous v0)",
            "requested (anonymous (s1 v0))",
            "requested (anonymous v1)",
            "requested (anonymous (s1 v1))",
        ],
    );
    assert!(
        text.contains("by r(f(a), f(b))") && text.contains("by r(a, b)"),
        "{text}"
    );
}

#[test]
fn a_deep_term_that_z3_names_is_read() {
    let text = asked(
        "r(x: T) { P(x) implies P(f(x)) }",
        "(a: T) { P(f(a)) implies P(f(f(a))) }",
        &["requested (r0 (let ((a!1 (s1 v0))) a!1))"],
    );
    assert!(text.contains("by r(f(a))"), "{text}");
}

#[test]
fn a_goal_that_can_fail_is_called_so() {
    let reply = answered(&source(&["A implies B"], "B", ""), "sat\n");
    let told = reply["error"].as_str().unwrap();
    assert_eq!(told, "B does not follow from the rules offered here.");
}

#[test]
fn a_lone_if_gets_its_else() {
    let rules = ["A implies B", "not A implies B"];
    let text = source(&rules, "B", "    if A {\n        B by r0\n    }\n");
    let reply = reply(&text);
    let text = reply["proposal"].as_str().unwrap();
    let end = "    if A {\n        B by r0\n    } else {\n        B by r1\n    }\n    close\n}\n";
    assert!(text.ends_with(end), "{text}");
}

#[test]
fn a_case_on_one_line_stays_so_or_is_broken_whole() {
    let rules = ["A or B", "A implies C", "B implies D", "D implies C"];
    let body = "\tcases {\n\t\tA { }\n\t\tB { D by r2 }\n\t}\n";
    let body = format!("\tA or B by r0\n{body}");
    let reply = reply(&source(&rules, "C", &body));
    let text = reply["proposal"].as_str().unwrap();
    assert!(text.contains("\n\t\tA { C by r1 }\n"), "{text}");
    let broken = "\n\t\tB {\n\t\t\tD by r2\n\t\t\tC by r3\n\t\t}\n";
    assert!(text.contains(broken), "{text}");
}

#[test]
fn what_is_there_already_is_not_said_again() {
    // The block leaves `not E` behind, and D is the goal itself.
    let rules = ["E implies not B", "E implies B"];
    let text = proof(&rules, "not E", "");
    assert!(text.ends_with("false by lnc(B) }"), "{text}");
    let rules = ["A iff D", "B implies (not D and A)"];
    let text = proof(&rules, "B implies D", "");
    assert!(text.ends_with("assume B D by A"), "{text}");
}

#[test]
fn a_line_of_the_author_that_lacks_a_fact_is_named() {
    let body = "    if A {\n    } else {\n        A or B by B\n    }\n";
    let reply = reply(&source(&["not A implies B"], "A or B", body));
    let told = reply["error"].as_str().unwrap();
    let start = "Your line `A or B by B` still lacks something. Still need B";
    assert!(told.starts_with(start), "{told}");
}

#[test]
fn a_case_in_a_case_is_one_case() {
    let rules = [
        "(not E or C) implies A",
        "(A or not B) implies D",
        "D iff not A",
    ];
    let goal = "(B implies not C) and (not C implies E)";
    let text = proof(&rules, goal, "");
    assert!(text.contains("if B and C { A by r0"), "{text}");
    let rules = ["(B and not A) implies C", "C iff (A iff B)"];
    let text = proof(&rules, "A or not B", "");
    assert!(
        text.ends_with("if not A and B { C by r0 not C by not A and B false by lnc(C) }"),
        "{text}"
    );
}

#[test]
fn a_guess_at_what_cases_share_is_given_up_where_it_fails() {
    let rules = ["A or B", "A implies C", "B implies D", "D implies C"];
    let body = "    A or B by r0\n    cases {\n        A { }\n        B { D by r2 }\n    }\n";
    let text = proof(&rules, "C", body);
    assert!(
        text.contains("A { C by r1 } B { D by r2 C by r3 }"),
        "{text}"
    );
}

#[test]
fn a_file_with_data_types_is_left_alone_and_told_so() {
    let head = "data Day { Work, Rest }\npredicate P(Day)\n\
        postulate spec p(d: Day) { P(d) }\nspec goal(d: Day) { P(d) }\nproof goal {\n";
    for body in [
        "close\n}\n",
        "match d {\nWork { }\nRest { }\n}\nclose\n}\n",
        "}\n",
    ] {
        let raw = suggest_steps_source(&format!("{head}{body}"), |_| panic!("asked Z3"));
        let reply: Value = serde_json::from_str(&raw).unwrap();
        assert!(reply["proposal"].is_null());
        let told = reply["error"].as_str().unwrap();
        assert!(told.contains("has data types or definitions"), "{told}");
    }
    let below = "predicate A spec a { A } spec b { A } postulate spec p { A }\n\
        proof a { A by b\nclose }\nproof b {\nclose\n}\n";
    let raw = suggest_steps_source(below, |_| panic!("asked Z3"));
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert!(reply["proposal"].is_null());
    let told = reply["error"].as_str().unwrap();
    assert!(told.contains("further down"), "{told}");
}

#[test]
fn an_assume_can_go_before_the_first_block() {
    let rules = ["(A and B) implies C", "(not A and B) implies C"];
    let blocks = "    if A {\n    } else {\n    }\n";
    for body in [blocks, "    if A {\n    }\n"] {
        assert_eq!(
            proof(&rules, "B implies C", body),
            "assume B if A { C by r0 } else { C by r1 }"
        );
    }
    let body = "    if not C {\n    }\n";
    proof(&["C implies B"], "not B implies (C implies not A)", body);
}

#[test]
fn an_or_that_the_cases_need_is_stated_before_them() {
    let rules = ["A or B", "A implies C", "B implies C"];
    let body = "    cases {\n        A { C by r1 }\n        B { C by r2 }\n    }\n";
    assert_eq!(
        proof(&rules, "D implies C", &format!("    assume D\n{body}")),
        "assume D A or B by r0 cases { A { C by r1 } B { C by r2 } }"
    );
}

#[test]
fn a_goal_that_is_there_is_not_shown_again() {
    let text = proof(&["B", "B implies not A"], "(A and C) implies B", "");
    assert_eq!(text, "B by r0 assume A and C");
    let text = proof(&["A or C"], "C or A or B", "");
    assert_eq!(text, "A or C by r0 C or A or B by A or C");
}

#[test]
fn what_both_cases_reach_ends_the_proof_once() {
    let rules = ["B implies A", "not B implies A"];
    let text = proof(&rules, "A or C", "");
    assert_eq!(text, "if B { A by r0 } else { A by r1 }");
}

#[test]
fn a_rule_that_two_equal_terms_break_is_filled_in() {
    let text = asked("r(x: T, y: T) { not x = y }", "(a: T) { P(a) }", &[]);
    assert!(text.contains("\nfalse by r(a, a)\nclose"), "{text}");
    let rule = "r(x: T, y: T) { (x = x or P(y)) implies not P(f(x)) }";
    let text = asked(rule, "(a: T) { not P(f(a)) }", &["requested (r0 v0)"]);
    assert!(text.contains("not P(f(a)) by r(a, a)"), "{text}");
}
