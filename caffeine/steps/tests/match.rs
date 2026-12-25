//! Data types and `match`. The files under `match/` are whole examples: the
//! ones that check, and the ones that must not.
#![forbid(unsafe_code)]
use caffeine_steps::{check_source, record_source};
use serde_json::Value;
use std::path::Path;

const LISTS: &str = include_str!("../../examples/steps/lists.caf");
const HEAD: &str = "sort Thing
    data List { Empty, Cons(head: Thing, tail: List) }
    data Color { Red, Green, Blue }
    data Box { Wrap(inner: Color) }
    predicate P(Thing) predicate G() predicate H()
    postulate spec g() { G() }
    postulate spec all(x: Thing) { P(x) }
";

fn at_end(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap_or(0))).unwrap()
}

fn proof(params: &str, says: &str, body: &str) -> Value {
    at_end(&format!(
        "{HEAD} spec s({params}) {{ {says} }}\nproof s {{\n{body}\nclose }}"
    ))
}

#[track_caller]
fn checks(params: &str, says: &str, body: &str) -> Value {
    let doc = proof(params, says, body);
    assert_eq!(doc["checked"], true, "{says}\n{body}\n{}", doc["error"]);
    doc
}

#[track_caller]
fn refused(params: &str, says: &str, body: &str, message: &str) {
    let doc = proof(params, says, body);
    assert_ne!(doc["checked"], true, "{says}\n{body}");
    let error = doc["error"]["message"].as_str().unwrap();
    assert!(error.contains(message), "{error}");
}

fn files(folder: &str) -> Vec<(String, Value)> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/match")
        .join(folder);
    let files = std::fs::read_dir(folder).unwrap().map(|file| {
        let path = file.unwrap().path();
        let doc = at_end(&std::fs::read_to_string(&path).unwrap());
        (path.display().to_string(), doc)
    });
    files.collect()
}

#[test]
fn whole_examples_check() {
    let files = files("checks");
    assert_eq!(files.len(), 19);
    for (name, doc) in files {
        assert_eq!(doc["checked"], true, "{name}: {}", doc["error"]);
    }
}

#[test]
fn whole_examples_are_refused() {
    let files = files("refused");
    assert_eq!(files.len(), 9);
    for (name, doc) in files {
        assert_ne!(doc["checked"], true, "{name}");
        assert!(doc["error"]["message"].is_string(), "{name}");
    }
}

#[test]
fn lists_check_without_definitions_and_assume_no_facts_of_their_type() {
    let doc = at_end(LISTS);
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    let text = doc.to_string();
    assert!(text.contains("appendCons") && text.contains("hasHead"));
    let error = record_source(LISTS).err().unwrap();
    assert!(error.contains("does not know"), "{error}");
}

#[test]
fn values_of_a_type_are_known_by_form_and_parts() {
    for (params, says) in [
        (
            "x: Thing",
            "Cons(x, Empty) is Cons and not Cons(x, Empty) is Empty",
        ),
        ("x: Thing, p: List", "P(head(Cons(x, p))) implies P(x)"),
        (
            "t: List, x: Thing, p: List",
            "t = Cons(x, p) and P(head(t)) implies P(x)",
        ),
        (
            "a: List, b: List, x: Thing, y: Thing, p: List, q: List",
            "a = Cons(x, p) and b = Cons(y, q) and a = b implies x = y and p = q",
        ),
        (
            "a: List, b: List",
            "a is Cons and b is Empty implies not a = b",
        ),
        (
            "a: Thing, b: Thing, c: Thing",
            "not b = c implies not Cons(a, Cons(b, Empty)) = Cons(a, Cons(c, Empty))",
        ),
        (
            "a: List, b: List",
            "a is Cons and b is Cons and head(a) = head(b) and tail(a) = tail(b) implies a = b",
        ),
        (
            "a: Color, b: Color",
            "not a = Red and not a = Green and a = b implies b is Blue",
        ),
        (
            "w: Box",
            "not w = Wrap(Red) and not w = Wrap(Green) implies inner(w) = Blue",
        ),
    ] {
        checks(params, says, "");
    }
    // No value is ever smaller than itself here: that is not known yet.
    refused("t: List, x: Thing", "not t = Cons(x, t)", "", "Still need");
    refused("c: Color", "c = Red or c = Green", "", "Still need");
}

#[test]
fn a_statement_asks_for_a_part_only_where_it_is() {
    checks("t: List", "t = Empty or P(head(t)) or not P(head(t))", "");
    checks("t: List", "t is Cons and P(head(t)) implies P(head(t))", "");
    for says in [
        "P(head(t)) implies t is Cons or H()",
        "t is Cons or P(head(t))",
    ] {
        refused("t: List", says, "", "is there only if `t is Cons`");
    }
}

#[test]
fn shared_facts_leave_with_their_long_names() {
    let body = "assume t is Cons
        match t { Cons(x, Empty) { P(x) by all(x) } Cons(y, _) { P(y) by all(y) }
        else { false by t is Cons } }";
    let doc = checks("t: List", "t is Cons implies P(head(t))", body);
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    let inside = |fact: &&Value| fact["formula"] == "P(x)";
    let outside = |fact: &&Value| fact["formula"] == "P(head(t))";
    assert!(facts.iter().any(|fact| inside(&fact)));
    assert!(facts.iter().any(|fact| outside(&fact)));
}

#[test]
fn the_order_of_the_values_does_not_matter() {
    let rows = "assume a = Green implies false";
    for (values, headings) in [
        ("a, b", ["Red, _", "Blue, Red", "Blue, _"]),
        ("b, a", ["_, Red", "Red, Blue", "_, Blue"]),
    ] {
        let arms = headings.map(|heading| format!("{heading} {{ H() by h() }}"));
        let src = format!(
            "{HEAD} postulate spec h() {{ H() }}
            spec s(a: Color, b: Color) {{ (a = Green implies false) implies H() }}
            proof s {{ {rows}\nmatch {values} {{ {} }}\nclose }}",
            arms.join("\n")
        );
        let doc = at_end(&src);
        assert_eq!(doc["checked"], true, "{values}: {}", doc["error"]);
    }
}

#[test]
fn a_missing_form_is_named() {
    let doc = proof(
        "t: List",
        "G()",
        "match t { Cons(_, Empty) { G() by g() } Empty { G() by g() } }",
    );
    let note = &doc["scope"]["tree"]["blocks"][0]["note"]["message"];
    assert_eq!(note, "Nothing is lifted. Missing: Cons(_, Cons(_, _))");
}

#[test]
fn headings_are_read_with_care() {
    for (heading, message) in [
        ("Cons(x, x)", "already stands for a value"),
        ("Cons(t, _)", "already stands for a value"),
        ("Cons(P, _)", "already declared"),
        ("Cons(_)", "has 2 parts"),
        ("Red", "is not a form of List"),
        ("Conz", "says nothing"),
        ("_", "says nothing"),
    ] {
        let body = format!("match t {{ {heading} {{ G() by g() }} else {{ G() by g() }} }}");
        refused("t: List", "G()", &body, message);
    }
    refused(
        "x: Thing",
        "G()",
        "match x { Red { G() by g() } }",
        "has no forms",
    );
}

#[test]
fn a_part_that_may_not_be_there_gets_a_note() {
    let doc = checks("t: List", "G()", "P(head(t)) by all(head(t))\nG() by g()");
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    assert_eq!(
        facts[0]["notices"][0]["code"], "part_not_known",
        "{}",
        facts[0]
    );
}

#[test]
fn declarations_are_refused_that_cannot_be_meant() {
    for (src, message) in [
        ("data A { F(b: B) } data B { K(a: A) }", "no way to build"),
        ("sort T data A { F(p: T, p: T) }", "Two parts"),
        ("sort T sort U data A { F(p: T), K(p: U) }", "another type"),
        ("data A { F } data B { F }", "F"),
        (
            "sort T predicate p(T) data A { F(p: T) }",
            "another declaration",
        ),
    ] {
        let doc = at_end(src);
        let error = doc["error"]["message"].as_str().unwrap();
        assert!(error.contains(message), "{src}: {error}");
    }
}

#[test]
fn the_words_stay_names_in_a_file_without_data() {
    let doc = at_end(
        "sort T predicate is(T) predicate match(T) spec s(data: T) { is(data) implies is(data) }
        proof s { assume is(data)\nclose }",
    );
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
}
