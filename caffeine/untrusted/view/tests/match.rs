//! Data types and `match`. The files under `match/` are whole examples: the
//! ones that check, and the ones that must not.
#![forbid(unsafe_code)]
mod answers;

use caffeine_view::{check_source, record_source};
use serde_json::Value;
use std::path::Path;

const LISTS: &str = include_str!("../../../examples/lists.caf");
const HEAD: &str = "sort Thing
    data List { Empty, Cons(head: Thing, tail: List) }
    data Color { Red, Green, Blue }
    data Box { Wrap(inner: Color) }
    predicate P(Thing) predicate G() predicate H()
    postulate spec g() { G() }
    postulate spec all(x: Thing) { P(x) }
";

fn at_end(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("done").unwrap_or(0))).unwrap()
}

fn proof(params: &str, says: &str, body: &str) -> Value {
    at_end(&format!(
        "{HEAD} spec s({params}) {{ {says} }}\nproof s {{\n{body}\ndone }}"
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
        .join("../../tests/match")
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
    assert_eq!(files.len(), 54);
    for (name, doc) in files {
        assert_eq!(doc["checked"], true, "{name}: {}", doc["error"]);
    }
}

#[test]
fn whole_examples_are_refused() {
    answers::answered("match/refused", 43);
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
            proof s {{ {rows}\nmatch {values} {{ {} }}\ndone }}",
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
fn a_short_name_gets_the_note_that_its_value_gets() {
    let notes = |body: &str| {
        let doc = checks("t: List", "G()", body);
        doc["scope"]["tree"]["facts"][0]["notices"][0]["message"].clone()
    };
    let long = notes("P(head(t)) by all(head(t))\nG() by g()");
    let short = notes("let h = head(t)\nP(h) by all(h)\nG() by g()");
    assert!(long.is_string());
    assert_eq!(long, short);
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
        proof s { assume is(data)\ndone }",
    );
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
}

const TREES: &str = "sort Thing
    data List { Empty, Cons(head: Thing, tail: List) }
    data Tree { Leaf, Node(left: Tree, label: Thing, right: Tree) }
    data Rose { Bud, Branch(kids: Roses) }
    data Roses { None, More(first: Rose, rest: Roses) }
    predicate P(List) predicate G()
    function f(List) -> List
    postulate spec g() { G() }
";

fn trees(params: &str, says: &str, body: &str) -> Value {
    at_end(&format!(
        "{TREES} spec goal({params}) {{ {says} }}\nproof goal {{\n{body}\ndone }}"
    ))
}

#[test]
fn no_value_is_a_part_of_itself() {
    let params = "t: List, s: List, u: List, x: Thing, y: Thing, a: Tree, b: Tree,
        r: Rose, k: Roses, l: Roses";
    for says in [
        "not t = Cons(x, t)",
        "not Cons(x, t) = t",
        "not t = Cons(x, Cons(y, Cons(x, t)))",
        "not (t = Cons(x, s) and s = Cons(y, t))",
        "not (s = Cons(y, t) and t = Cons(x, s))",
        "not (t = Cons(x, s) and s = u and u = Cons(y, t))",
        "not (t = u and f(u) = s and t = Cons(x, f(t)) and s = t)",
        "not (t is Cons and tail(t) = t)",
        "not (t is Cons and tail(t) is Cons and tail(tail(t)) = t)",
        "tail(t) = t and t is Cons implies G()",
        "t = Cons(x, s) implies not s = t",
        "t = Cons(x, Cons(y, s)) implies not s = t",
        "not a = Node(b, x, Node(Leaf, y, a))",
        "not (a = Node(Leaf, x, b) and b = Node(a, y, Leaf))",
        "not r = Branch(More(r, k))",
        "not (r = Branch(k) and k = More(Bud, l) and l = More(r, None))",
        "t = Cons(x, t) or G() implies G()",
        "t is Cons implies not tail(t) = t or G()",
    ] {
        let doc = trees(params, says, "");
        assert_eq!(doc["checked"], true, "{says}: {}", doc["error"]);
    }
    for says in [
        "not t = Cons(x, s)",
        "not (t = Cons(x, s) and s = Cons(y, u))",
        "not (t = Cons(x, f(t)))",
        "not (t = Cons(x, s) and P(t) and P(s))",
        "not (a = Node(b, x, b) and not b = Leaf)",
    ] {
        assert_ne!(trees(params, says, "")["checked"], true, "{says}");
    }
}

#[test]
fn a_part_of_an_empty_list_may_be_anything() {
    // A statement may not say this, but a proof line may.
    let empty = "postulate spec same(t: List) { t = t }
        function h(List) -> List
        postulate spec end(t: List) { h(t) = t }";
    for (body, open) in [
        (
            "cases { tail(t) = t { G() by tail(t) = t } else { G() by g() } }",
            true,
        ),
        (
            "cases { t is Cons and tail(t) = t { G() by t is Cons and tail(t) = t }
            else { G() by g() } }",
            false,
        ),
    ] {
        let doc = at_end(&format!(
            "{TREES} {empty} spec goal(t: List) {{ G() }}\nproof goal {{\n{body}\ndone }}"
        ));
        assert_eq!(doc["checked"] != true, open, "{body}: {}", doc["error"]);
    }
}

#[test]
fn a_circle_ends_with_its_branch() {
    let params = "t: List, s: List, x: Thing";
    let body = "cases {
        t = Cons(x, s) and s = t { P(t) by t = Cons(x, s) and s = t }
        else { P(t) by s = t }
    }";
    assert_ne!(trees(params, "P(t)", body)["checked"], true);
    let body = "if s = t { if t = Cons(x, s) { P(t) by t = Cons(x, s) } }
        P(t) by t = Cons(x, s)";
    assert_ne!(
        trees(params, "t = Cons(x, s) implies P(t)", body)["checked"],
        true
    );
    // Each cited equation can close a circle of its own.
    for cited in ["t = Cons(x, t)", "s = Cons(x, s)"] {
        let body = format!("assume t = Cons(x, t) and s = Cons(x, s)\nP(t) by {cited}");
        let says = "(t = Cons(x, t) and s = Cons(x, s)) implies P(t)";
        let doc = trees(params, says, &body);
        assert_eq!(doc["checked"], true, "{cited}: {}", doc["error"]);
    }
}

#[test]
fn a_message_says_why_no_value_fits() {
    let doc = trees("t: List, x: Thing", "t = Cons(x, t)", "");
    let error = doc["error"]["message"].as_str().unwrap();
    assert!(
        error.contains("A value cannot be a part of itself"),
        "{error}"
    );
}

#[test]
fn a_note_changes_nothing_for_the_lines_below() {
    let src = |line: &str| {
        format!(
            "{TREES} postulate spec any(t: List) {{ G() }}
            postulate spec whole(t: List) {{ P(Empty) and P(Cons(head(Cons(x, t)), t)) }}
            spec goal(t: List) {{ P(t) }} proof goal {{ {line}\ndone }}"
        )
        .replace("whole(t: List)", "whole(x: Thing, t: List)")
    };
    // Asking for the note must not make `t` a tested value.
    let doc = at_end(&src(
        "G() by any(tail(t))\nP(Empty) by whole(head(t), tail(t))",
    ));
    assert_ne!(doc["checked"], true);
}

const TWO: &str = "sort D data K { A, B(p: D) } predicate P(K)
    postulate spec r(k: K) { P(k) }
    postulate spec all(k: K, x: D) { P(k) }
";

fn two(params: &str, says: &str, body: &str) -> Value {
    at_end(&format!(
        "{TWO} spec s({params}) {{ {says} }}\nproof s {{\n{body}\ndone }}"
    ))
}

#[test]
fn a_test_is_the_equation_that_it_is_short_for() {
    for says in ["B(y) is B", "B(y) = B(p(B(y)))"] {
        let doc = two(
            "u: K, y: D",
            &format!("{says} or P(u)"),
            &format!("{says} or P(u) by r(u)"),
        );
        assert_eq!(doc["checked"], true, "{says}: {}", doc["error"]);
    }
    let body =
        "cases { P(u) { B(y) is B or P(u) by P(u) } else { B(y) = B(p(B(y))) or P(u) by r(u) } }";
    let doc = two("u: K, y: D", "B(y) is B", body);
    assert_eq!(
        doc["scope"]["tree"]["blocks"][0]["lifted"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn the_order_of_impossible_branches_does_not_matter() {
    let b = "B(_) { not P(A) implies not A = B(x) by B(x) = B(p(B(x))) }";
    let a = "A { match B(x) { B(_) { false by B(x) = A } } }";
    for branches in [[a, b], [b, a]] {
        let body = format!("match B(x) {{ {} }}", branches.join("\n"));
        let doc = two("u: K, x: D", "x = x", &body);
        assert_eq!(doc["checked"], true, "{body}: {}", doc["error"]);
    }
}

#[test]
fn a_note_reads_the_place_where_the_line_stands() {
    let notes = |body: &str| {
        let doc = two("k: K", "k is B implies P(k)", body);
        assert_eq!(doc["checked"], true, "{}", doc["error"]);
        doc.to_string().matches("part_not_known").count()
    };
    assert_eq!(notes("assume k is B\nP(k) by all(k, p(k))"), 0);
    assert_eq!(notes("P(k) by all(k, p(k))"), 1);
}
