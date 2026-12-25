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

#[test]
fn an_unfinished_block_says_its_form_and_its_headings() {
    for (text, form, headings) in [
        ("cases { ", "cases", vec![]),
        (
            "cases { A { F by af } else B { ",
            "cases",
            vec!["A", "else B"],
        ),
        ("if A { ", "if", vec!["A"]),
        ("if A { F by af } else { ", "if", vec!["A", "else"]),
    ] {
        let tree = tree(text);
        let block = &tree["blocks"][0];
        assert_eq!(block["form"], form, "{text}");
        assert_eq!(block["finished"], false);
        assert_eq!(block["lifted"], json!([]));
        assert_eq!(block["note"], Value::Null);
        let arms = block["arms"].as_array().unwrap().iter();
        let arms: Vec<_> = arms.map(|arm| arm["heading"].as_str().unwrap()).collect();
        assert_eq!(arms, headings, "{text}");
        // No branch announces a claim, so only the goal of the spec is open.
        assert_eq!(tree["goals"].as_array().unwrap().len(), 1);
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
