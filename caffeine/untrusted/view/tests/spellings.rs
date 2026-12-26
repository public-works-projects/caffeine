#![forbid(unsafe_code)]
//! `lem(P)`, `P or not P`, `lnc(P)` and `not (P and not P)` name one split.
//! Whichever the author writes, the line gets the same proof.
use caffeine_view::check_source;
use serde_json::{Value, json};
use std::fmt::Write;

fn spellings(pivot: &str) -> [String; 4] {
    [
        format!("lem({pivot})"),
        format!("{pivot} or not {pivot}"),
        format!("lnc({pivot})"),
        format!("not ({pivot} and not {pivot})"),
    ]
}

/// State the rows, then the split itself if `stated`, then the claim.
fn check(rows: &[String], stated: Option<&str>, claim: &str, reason: &str) -> Value {
    let mut src = "predicate A predicate B predicate C predicate R\n".to_owned();
    let mut lines = String::new();
    for (i, row) in rows.iter().enumerate() {
        writeln!(src, "postulate spec r{i} {{ {row} }}").unwrap();
        writeln!(lines, "{row} by r{i}").unwrap();
    }
    if let Some(pivot) = stated {
        let [name, split, ..] = spellings(pivot);
        writeln!(lines, "{split} by {name}").unwrap();
    }
    write!(src, "spec t {{ {claim} }}\nproof t {{\n{lines}").unwrap();
    write!(src, "{claim} by {reason}\ndone }}").unwrap();
    serde_json::from_str(&check_source(&src, src.rfind("done").unwrap())).unwrap()
}

/// The tree without what must differ: the written reason and the places.
fn bare(value: &Value) -> Value {
    match value {
        Value::Array(items) => items.iter().map(bare).collect(),
        Value::Object(map) => map
            .iter()
            .filter(|(key, _)| !["span", "start", "end", "reason"].contains(&key.as_str()))
            .map(|(key, item)| (key.clone(), bare(item)))
            .collect(),
        _ => value.clone(),
    }
}

#[test]
fn every_spelling_of_a_split_gives_the_same_proof() {
    for pivot in ["A", "(A and B)"] {
        let [_, split, _, clash] = spellings(pivot);
        let claims = [
            (
                "not R",
                vec![
                    format!("R implies {pivot}"),
                    format!("R implies not {pivot}"),
                ],
            ),
            (
                "C",
                vec![
                    format!("{pivot} implies C"),
                    format!("not {pivot} implies C"),
                ],
            ),
            ("false", vec![pivot.to_owned(), format!("not {pivot}")]),
            (&*split, vec![]),
            (&*clash, vec![]),
        ];
        for (claim, rows) in claims {
            for stated in [None, Some(pivot)] {
                let docs = spellings(pivot).map(|reason| {
                    let doc = check(&rows, stated, claim, &reason);
                    assert_eq!(doc["checked"], true, "{claim} by {reason}: {doc}");
                    doc
                });
                let tree = &docs[0]["scope"]["tree"];
                for doc in &docs {
                    assert_eq!(bare(&doc["scope"]["tree"]), bare(tree), "{claim}");
                }
                // The split is cited only where it stands as a row.
                let places = tree["placements"].as_array().unwrap();
                let at = |place: &Value| place["facts"].clone();
                let cited = stated.map_or(json!([]), |_| at(&places[places.len() - 2]));
                let last = at(places.last().unwrap());
                assert_eq!(last.as_array().unwrap().len(), 1, "{claim}: {tree}");
                let line = &tree["facts"][last[0].as_u64().unwrap() as usize];
                assert_eq!(line["cited"], cited, "{claim}: {tree}");
            }
        }
    }
}

#[test]
fn no_spelling_makes_an_unrelated_split_a_reason() {
    for pivot in ["A", "(A and B)"] {
        for reason in spellings(pivot) {
            let doc = check(&["R".to_owned()], None, "R", &reason);
            assert_eq!(doc["status"], "open", "{reason}: {doc}");
            let message = doc["error"]["message"].as_str().unwrap();
            assert!(message.contains("plays no part"), "{message}");
        }
    }
}
