#![forbid(unsafe_code)]
//! `F by cases { .. }` is the blocks and then `F by` the `or` of their
//! headings. A case holds exactly its heading.
use caffeine_steps::{check_source, record_source};
use serde_json::{Value, json};

const NAMES: &str = "predicate A predicate B predicate C predicate F\n\
    postulate spec ab { A or B }\npostulate spec bc { B or C }\n\
    postulate spec ca { C or A }\npostulate spec abc { A or B or C }\n\
    postulate spec af { A implies F }\npostulate spec bf { B implies F }\n\
    postulate spec cf { C implies F }\npostulate spec ba { B implies A }\n\
    postulate spec bnf { (not A and B) implies F }\n\
    postulate spec nnf { (not A and not B) implies F }\n\
    postulate spec abf { (A and B) implies F }\n\
    postulate spec bcf { (B and C) implies F }\n\
    postulate spec caf { (C and A) implies F }\n\
    postulate spec dead { B implies not A }\n";

fn source(proof: &str) -> String {
    format!("{NAMES}spec t {{ F }}\nproof t {{\n{proof}\nclose\n}}\n")
}

fn reply(proof: &str) -> Value {
    let src = source(proof);
    let at = src.rfind("close").unwrap();
    serde_json::from_str(&check_source(&src, at)).unwrap()
}

fn checks(proof: &str) -> Value {
    let doc = reply(proof);
    assert_eq!(doc["checked"], true, "{proof}\n{}", doc["error"]);
    assert!(record_source(&source(proof)).is_ok(), "{proof}");
    doc
}

fn refused(proof: &str) -> String {
    let doc = reply(proof);
    assert_eq!(doc["checked"], false, "{proof}");
    doc["error"]["message"].as_str().unwrap().to_owned()
}

fn rows(doc: &Value) -> &[Value] {
    doc["scope"]["tree"]["facts"].as_array().unwrap()
}

#[test]
fn the_block_is_short_for_blocks_and_the_or_of_their_headings() {
    for (short, long) in [
        (
            "F by cases { A { F by af } B { F by bf } }",
            "if A { F by af }\nif B { F by bf }\nF by A or B",
        ),
        (
            "F by cases { A { F by af } else B { F by bnf } else { F by nnf } }",
            "if A { F by af }\nif not A and B { F by bnf }\nif not A and not B { F by nnf }\n\
             F by A or (not A and B) or (not A and not B)",
        ),
        (
            "F by if A { F by af } else { B by ab\nF by bf }",
            "if A { F by af }\nif not A { B by ab\nF by bf }\nF by A or not A",
        ),
        // Without the reason it is only the blocks.
        (
            "cases { A { F by af } B { F by bf } }\nF by A or B",
            "if A { F by af }\nif B { F by bf }\nF by A or B",
        ),
    ] {
        let known = "A or B by ab\n";
        let last = [short, long].map(|proof| {
            let doc = checks(&format!("{known}{proof}"));
            let row = rows(&doc).last().unwrap().clone();
            assert_eq!(row["scope"], 0);
            [row["formula"].clone(), row["reason"].clone()]
        });
        assert_eq!(last[0], last[1]);
    }
}

#[test]
fn a_case_holds_exactly_its_heading() {
    let told = refused("A or B by ab\nF by cases { B { F by bnf } A { F by af } }");
    assert_eq!(told, "bnf needs not A");
    checks("A or B by ab\nF by cases { A { F by af } else B { F by bnf } }");
    // The denial that `else` adds has to be covered too.
    let told = refused("B or C by bc\nF by cases { B { F by bf } else A { F by af } }");
    assert!(told.contains("Missing: C, not B, not A"), "{told}");
}

#[test]
fn a_case_can_end_early() {
    let three = "A or B or C by abc\n";
    // In an earlier case, in a contradiction, and in nothing at all.
    checks(&format!(
        "{three}F by cases {{ A {{ F by af }} B {{ A by ba }} C {{ F by cf }} }}"
    ));
    checks(&format!(
        "{three}F by cases {{ A {{ F by af }} C {{ F by cf }} B {{ A by ba\nnot A by dead\nfalse by A }} }}"
    ));
    checks("B implies A by ba\nA or B by ab\nF by cases { A { F by af } B { } }");
    let told = refused(&format!(
        "{three}F by cases {{ B {{ A by ba }} A {{ F by af }} C {{ F by cf }} }}"
    ));
    assert_eq!(told, "Still need F under B");
}

#[test]
fn a_case_can_end_in_cases_of_its_own() {
    let nested = "F by cases {\n\
        A { B or C by bc\nB { F by abf } C { F by caf } }\n\
        else { B by ab\nC by ca\nF by bcf }\n}";
    let doc = checks(nested);
    let arms = doc["scope"]["tree"]["scopes"].as_array().unwrap();
    let parents: Vec<_> = arms.iter().map(|arm| arm["parent"].clone()).collect();
    assert_eq!(
        parents,
        [json!(null), json!(0), json!(1), json!(1), json!(0)]
    );
    let told = refused(&nested.replace("C { F by caf } }", "C { F by caf }\nF by abf }"));
    assert_eq!(
        told,
        "Only a case can stand here, a condition and then `{ .. }`"
    );
    // A case needs a claim to be for.
    let told = refused("if A { B { F by bf } }\nF by af");
    assert!(told.starts_with("A case belongs in"), "{told}");
}

#[test]
fn the_reply_shows_the_block_as_the_reason() {
    let proof = "A or B by ab\nF by cases { A { F by af } else B { A by ba } }";
    let (doc, src) = (checks(proof), source(proof));
    let cut = |span: &Value| {
        let [start, end] = ["start", "end"].map(|k| span[k].as_u64().unwrap() as usize);
        src[start..end].to_owned()
    };
    let last = rows(&doc).last().unwrap();
    assert_eq!(cut(&last["span"]), proof.split_once('\n').unwrap().1);
    assert!(cut(&last["reason_span"]).starts_with("cases {"));
    let arm = &doc["scope"]["tree"]["scopes"][2];
    assert_eq!(arm["heading"], "else B");
    assert_eq!(arm["supposition"], "not A and B");
    assert_eq!(arm["assumptions"].as_array().unwrap().len(), 2);
    // What the brace shows rests on the case above.
    let end = rows(&doc)
        .iter()
        .find(|row| row["reading"] == "case_end")
        .unwrap();
    assert_eq!(end["scope"], 2);
    assert_eq!(end["conditional_inputs"][0]["formula"], "A implies F");
}

#[test]
fn a_missing_case_is_named() {
    let three = "A or B by ab\nB or C by bc\nC or A by ca\n";
    let pairs = "A and B { F by abf } B and C { F by bcf }";
    let told = refused(&format!("{three}F by cases {{ {pairs} }}"));
    assert_eq!(
        told,
        "The cases do not cover everything. Missing: A, C, not B"
    );
    checks(&format!(
        "{three}F by cases {{ {pairs} C and A {{ F by caf }} }}"
    ));
    assert!(refused("F by if A { F by af }").ends_with("Missing: not A"));
}

#[test]
fn cases_that_need_a_question_are_not_called_incomplete() {
    // Neither case is about C or D, but only they show that one must hold.
    let said = [
        ("w", "A or C or D"),
        ("x", "A or C or not D"),
        ("y", "B or not C or D"),
        ("z", "B or not C or not D"),
    ];
    let rules = said.map(|(name, says)| format!("postulate spec {name} {{ {says} }}\n"));
    let known = said.map(|(name, says)| format!("{says} by {name}\n"));
    let told = |cases: &str| {
        let proof = format!("{}F by cases {{ {cases} }}", known.concat());
        let new = format!("predicate D\n{}spec t", rules.concat());
        let src = source(&proof).replacen("spec t", &new, 1);
        let doc: Value = serde_json::from_str(&check_source(&src, 0)).unwrap();
        doc["error"]["message"].as_str().map(str::to_owned)
    };
    let cases = "A { F by af } B { F by bf }";
    let hint = told(cases).unwrap();
    assert!(hint.contains("Add `C { }` and `else { }`"), "{hint}");
    assert_eq!(told(&format!("{cases} C {{ }} else {{ }}")), None);
}
