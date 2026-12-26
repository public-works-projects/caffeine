//! Proofs that the steps of a function agree and leave nothing out, named on
//! its line. Whole examples stand under `tests/gluing`.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

fn folder(name: &str) -> PathBuf {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    tests.join(name)
}

fn example(name: &str) -> String {
    std::fs::read_to_string(folder("gluing").join(name)).unwrap()
}

fn run(source: &str) -> Value {
    serde_json::from_str(&check_source(source, 0)).unwrap()
}

fn row<'d>(rows: &'d Value, key: &str, name: &str) -> &'d Value {
    let mut rows = rows.as_array().unwrap().iter();
    rows.find(|row| row[key] == name).unwrap()
}

// Whoever uses a step rests on what stands behind the proofs, and the
// function says so too.
#[test]
fn a_postulate_behind_a_proof_is_shown() {
    for (name, wanted) in [
        ("max.caf", json!([])),
        ("proof-postulated.caf", json!(["leAgree"])),
        ("proof-rests-on-a-postulate.caf", json!(["less"])),
    ] {
        let doc = run(&example(name));
        assert_eq!(doc["checked"], true, "{name}");
        assert_eq!(row(&doc["specs"], "name", "tie")["postulates"], wanted);
        let max = row(&doc["defined"], "name", "max");
        assert_eq!(max["postulates"], wanted);
        assert_eq!(max["proofs"], json!(["leAgree", "leTotal"]));
    }
    // A step that is cited by the name of its function.
    let doc = run(&example("named-by-the-function.caf"));
    let own = row(&doc["specs"], "name", "s");
    assert_eq!(own["postulates"], json!(["some"]));
}

// Without the proof there is no function, and no proof that uses it counts.
#[test]
fn without_the_proof_there_is_no_function() {
    for name in ["proof-missing.caf", "proof-unfinished.caf"] {
        let doc = run(&example(name));
        assert_eq!(doc["checked"], false);
        let named = doc["definitions"].as_array().unwrap();
        assert!(!named.contains(&json!("max")), "{name}");
        let tie = row(&doc["proofs"], "spec", "tie");
        assert_eq!(tie["status"], "waiting");
        assert_eq!(tie["waits"], json!(["leAgree"]));
        assert_eq!(tie["unfinished"], json!(["leAgree"]));
    }
}

#[test]
fn the_name_of_a_step_is_right_after_by() {
    let source = example("named-by-the-function.caf");
    let source = source.replace("by P(x)\n    done", "by A(x) or P(x)\n    done");
    let doc = run(&source);
    let message = doc["error"]["message"].as_str().unwrap();
    assert_eq!(message, "Write `P` directly after `by`");
}

// `.., prove SPEC and name it on the line of f: LINE`, done as it says.
// The spec is assumed, to see that it is all that lacks.
fn followed(source: &str, message: &str) -> Option<String> {
    let advice = message.split_once(", prove `")?.1;
    let mut parts = advice.split('`');
    let (spec, function, line) = (parts.next()?, parts.nth(1)?, parts.nth(1)?);
    let starts = [
        format!("function {function}"),
        format!("predicate {function}"),
    ];
    let start = starts.iter().find_map(|start| {
        let mut found = source.match_indices(start.as_str());
        let after = |at: usize| source[at + start.len()..].chars().next();
        found.find(|(at, _)| !after(*at).is_some_and(|c| c.is_alphanumeric() || c == '_'))
    });
    let start = start.unwrap().0;
    // The old line ends where the next declaration begins.
    let words = [
        "function ",
        "predicate ",
        "sort ",
        "data ",
        "spec ",
        "def ",
        "postulate ",
        "proof ",
    ];
    let rest = &source[start + 1..];
    let ends = words.iter().filter_map(|word| {
        let mut found = rest.match_indices(word);
        found
            .find(|(at, _)| rest[..*at].ends_with([' ', '\n']))
            .map(|found| start + 1 + found.0)
    });
    let end = ends.min().unwrap_or(source.len());
    let (above, below) = (&source[..start], &source[end..]);
    Some(format!("{above}postulate {spec}\n{line}\n{below}"))
}

#[test]
fn what_a_message_asks_for_is_enough() {
    let mut followed_to_the_end = 0;
    for folder in ["def-spec", "gluing"].map(folder) {
        for file in std::fs::read_dir(folder).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_none_or(|kind| kind != "caf") {
                continue;
            }
            let mut source = std::fs::read_to_string(&path).unwrap();
            for step in 0..20 {
                let doc = run(&source);
                let message = doc["error"]["message"].as_str().unwrap_or_default();
                let Some(next) = followed(&source, message) else {
                    let other = ["does not follow that they agree", "says nothing about"];
                    let again = step > 0 && other.iter().any(|text| message.contains(text));
                    assert!(!again, "{}: {message}\n{source}", path.display());
                    followed_to_the_end += usize::from(step > 0 && doc["checked"] == true);
                    break;
                };
                assert_ne!(step, 19, "{}: {message}", path.display());
                source = next;
            }
        }
    }
    assert!(followed_to_the_end > 10, "{followed_to_the_end}");
}

// The declarations and proofs of a file, each with all its lines.
fn items(source: &str) -> Vec<String> {
    let words = [
        "function ",
        "predicate ",
        "sort ",
        "data ",
        "spec ",
        "def ",
        "postulate ",
        "proof ",
    ];
    let mut items: Vec<String> = vec![];
    for line in source.lines().filter(|line| !line.starts_with("//")) {
        if words.iter().any(|word| line.starts_with(word)) {
            items.push(String::new());
        }
        if let Some(item) = items.last_mut() {
            *item += line;
            item.push('\n');
        }
    }
    items
}

// Where something stands makes no difference.
#[test]
fn no_order_lets_two_functions_vouch_for_each_other() {
    let mut seed = 5_u64;
    let mut next = |n: usize| {
        seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(11);
        (seed >> 33) as usize % n
    };
    for name in [
        "vouch-for-each-other.caf",
        "vouch-through-a-third.caf",
        "vouch-by-the-line-of-another.caf",
        "vouch-by-the-name-of-the-function.caf",
        "proof-rests-on-the-function-through-another.caf",
        "max.caf",
    ] {
        let mut items = items(&example(name));
        for _ in 0..400 {
            for at in (1..items.len()).rev() {
                items.swap(at, next(at + 1));
            }
            let source = items.concat();
            let checked = run(&source)["checked"] == true;
            assert_eq!(checked, name == "max.caf", "{source}");
        }
    }
}
