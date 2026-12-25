#![forbid(unsafe_code)]
//! Several proofs of one spec, and proofs of what was postulated.
use caffeine_steps::check_source;
use serde_json::{Value, json};

fn at(src: &str, offset: usize) -> Value {
    serde_json::from_str(&check_source(src, offset)).unwrap()
}

fn check(src: &str) -> Value {
    at(src, src.len())
}

fn checked(src: &str) -> Value {
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{src}\n{}", doc["error"]);
    doc
}

fn refused(src: &str, message: &str) -> Value {
    let doc = check(src);
    assert_eq!(doc["checked"], false, "{src}");
    assert_eq!(doc["error"]["message"], message);
    doc
}

// What each checked proof assumes, in the order of the proofs.
fn assumes(doc: &Value) -> Vec<(&str, &Value)> {
    let specs = doc["specs"].as_array().unwrap().iter();
    specs
        .map(|spec| (spec["name"].as_str().unwrap(), &spec["postulates"]))
        .collect()
}

const A: &str = "predicate A predicate B\n\
    postulate spec a { A }\npostulate spec ab { A implies B }\npostulate spec b { B }\n";

#[test]
fn a_spec_can_have_several_proofs() {
    let src = format!(
        "{A}spec t {{ B }}\nproof t {{\nB by b\nclose\n}}\n\
         proof t {{\nA by a\nB by ab\nclose\n}}\n\
         spec u {{ B }}\nproof u {{\nB by t\nclose\n}}\n"
    );
    let doc = checked(&src);
    let expected = [
        ("t", &json!(["b"])),
        ("t", &json!(["a", "ab"])),
        // The proof with the fewest assumptions counts for later uses.
        ("u", &json!(["b"])),
    ];
    assert_eq!(assumes(&doc), expected);
    let (first, second) = (src.find("proof t").unwrap(), src.rfind("proof t").unwrap());
    assert_eq!(doc["proofs"][0]["span"]["start"], first);
    assert_eq!(doc["proofs"][1]["span"]["start"], second);
}

#[test]
fn the_cursor_finds_a_proof_by_its_place() {
    let src = format!(
        "{A}spec t {{ B }}\nproof t {{\nB by b\nclose\n}}\n\
         proof t {{\nA by a\nB by ab\nclose\n}}\n"
    );
    for (start, facts) in [
        (src.find("proof t").unwrap(), 1),
        (src.rfind("proof t").unwrap(), 2),
    ] {
        let end = start + src[start..].find("close").unwrap();
        let scope = &at(&src, end)["scope"];
        assert_eq!(scope["span"]["start"], start);
        assert_eq!(scope["facts"].as_array().unwrap().len(), facts);
    }
}

#[test]
fn a_proof_replaces_its_postulate() {
    let before = format!("{A}spec u {{ B }}\nproof u {{\nB by b\nclose\n}}\n");
    let doc = checked(&before);
    assert_eq!(assumes(&doc), [("u", &json!(["b"]))]);
    assert_eq!(doc["postulates"], json!(["a", "ab", "b"]));
    let doc = checked(&format!("{before}proof b {{\nA by a\nB by ab\nclose\n}}\n"));
    // The earlier use of `b` is reported anew.
    let rests = json!(["a", "ab"]);
    assert_eq!(assumes(&doc), [("u", &rests), ("b", &rests)]);
    assert_eq!(doc["postulates"], rests);
    assert_eq!(doc["postulate_forms"]["b"], "inline");
}

#[test]
fn a_second_proof_cannot_lean_on_the_first() {
    let first = format!("{A}spec t {{ B }}\nproof t {{\nB by b\nclose\n}}\n");
    refused(
        &format!("{first}proof t {{\nB by t\nclose\n}}\n"),
        "`t` cannot be used in a proof of `t`",
    );
    let through = "spec u { B }\nproof u {\nB by t\nclose\n}\n";
    refused(
        &format!("{first}{through}proof t {{\nB by u\nclose\n}}\n"),
        "`u` rests on `t`. `t` cannot be used in a proof of `t`",
    );
    // With a proof of its own, `u` no longer rests on `t`.
    let own = "proof u {\nA by a\nB by ab\nclose\n}\n";
    checked(&format!(
        "{first}{through}{own}proof t {{\nB by u\nclose\n}}\n"
    ));
}

#[test]
fn two_postulates_cannot_prove_each_other_away() {
    let src = "predicate A\npostulate spec v { A }\npostulate spec w { A }\n\
        proof v {\nA by w\nclose\n}\n";
    let doc = checked(src);
    assert_eq!(doc["postulates"], json!(["w"]));
    refused(
        &format!("{src}proof w {{\nA by v\nclose\n}}\n"),
        "`v` rests on `w`. `w` cannot be used in a proof of `w`",
    );
}

#[test]
fn an_open_second_proof_leaves_the_first() {
    let first = format!("{A}spec t {{ B }}\nproof t {{\nB by b\nclose\n}}\n");
    let src = format!("{first}proof t {{\nA by a\nclose\n}}\n");
    let doc = check(&src);
    assert_eq!(doc["status"], "open");
    assert_eq!(assumes(&doc), [("t", &json!(["b"]))]);
    assert_eq!(doc["proofs"][0]["checked"], true);
    assert_eq!(doc["proofs"][1]["checked"], false);
    let doc = check(&format!("{first}proof t {{\nA by a\n"));
    assert_eq!(doc["scope"]["span"]["start"], first.len());
    assert_eq!(doc["scope"]["goals"][0]["met"], false);
    // An open proof of a postulate leaves it assumed.
    let doc = check(&format!("{A}proof b {{\nA by a\nclose\n}}\n"));
    assert_eq!(doc["postulates"], json!(["a", "ab", "b"]));
}

#[test]
fn one_spec_and_one_postulate_of_a_name() {
    let proof = "proof a {\nA by b\nclose\n}\n";
    let head = "predicate A\npostulate spec b { A }\nspec a { A }\n";
    refused(
        &format!("{head}postulate a\npostulate a\n{proof}"),
        "Spec `a` already has a justification",
    );
    refused(
        &format!("{head}spec a {{ A }}\n{proof}"),
        "Duplicate declaration `a`. Rename one declaration.",
    );
    checked(&format!("{head}postulate a\n{proof}{proof}"));
}
