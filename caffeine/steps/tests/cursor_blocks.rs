//! What the reply says at a cursor inside a block, and of a line whose
//! reason is true by its form.
use caffeine_steps::check_source;
use serde_json::{Value, json};

const HEAD: &str = "predicate A predicate B predicate F
    postulate spec ab { A or B }
    postulate spec af { A implies F }
    spec t { F or A }
    proof t { A or B by ab\n";

// An unfinished text, with the cursor at its end.
fn tree(text: &str) -> Value {
    let source = format!("{HEAD}{text}");
    let reply: Value = serde_json::from_str(&check_source(&source, source.len())).unwrap();
    reply["scope"]["tree"].clone()
}

fn cases(tree: &Value) -> Vec<(&str, bool)> {
    let goals = tree["goals"].as_array().unwrap().iter();
    let cases = goals.filter(|goal| goal["case"] == true);
    let cases = cases.map(|g| (g["formula"].as_str().unwrap(), g["met"] == true));
    cases.collect()
}

#[test]
fn a_case_wants_the_claim_of_its_block() {
    for (text, wanted) in [
        ("F by cases { A { ", vec![("F", false)]),
        ("F by cases { A { F by af ", vec![("F", true)]),
        ("F by cases { A { F by af } ", vec![]),
        (
            "F by cases { B { A by cases { B { ",
            vec![("A", false), ("F", false)],
        ),
        ("F by cases { B { A { ", vec![("F", false)]),
        ("cases { A { ", vec![]),
    ] {
        assert_eq!(cases(&tree(text)), wanted, "{text}");
    }
}

#[test]
fn an_unfinished_block_says_its_claim_and_its_headings() {
    for (text, claim, headings) in [
        ("F by cases { ", json!("F"), vec![]),
        ("cases { ", Value::Null, vec![]),
        (
            "F by cases { A { F by af } else B { ",
            json!("F"),
            vec!["A", "else B"],
        ),
        ("cases { A { ", Value::Null, vec!["A"]),
    ] {
        let tree = tree(text);
        let block = &tree["blocks"][0];
        assert_eq!(block["claim"], claim, "{text}");
        assert_eq!(block["finished"], false);
        let arms = block["arms"].as_array().unwrap().iter();
        let arms: Vec<_> = arms.map(|arm| arm["heading"].as_str().unwrap()).collect();
        assert_eq!(arms, headings, "{text}");
    }
    let done = tree("cases { A { } B { } }\n");
    assert_eq!(done["blocks"][0]["finished"], true);
}

#[test]
fn a_reason_true_by_form_names_the_block_that_says_it() {
    let claim = "A implies (B implies (A and B))";
    let inner = "B implies (A and B) by B implies (A and B)";
    let block = format!("if A {{ if B {{ A and B by A }}\n{inner} }}\n");
    for (before, cited) in [(block.as_str(), 1), ("", 0)] {
        let tree = tree(&format!("{before}{claim} by {claim}\n"));
        let row = tree["facts"].as_array().unwrap().last().unwrap();
        assert_eq!(row["formula"], claim);
        assert_eq!(row["support"], json!([]));
        let inputs = row["conditional_inputs"].as_array().map_or(0, Vec::len);
        assert_eq!(inputs, cited, "{row}");
        if cited > 0 {
            let body = row["conditional_inputs"][0]["body"].as_u64().unwrap();
            assert_eq!(tree["facts"][body as usize]["formula"], "A and B");
            assert_eq!(row["cited"], row["sources"]);
        }
    }
}
