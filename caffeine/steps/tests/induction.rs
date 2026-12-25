//! Proofs that use themselves at smaller values.
#![forbid(unsafe_code)]
use caffeine_steps::{check_source, tokens_json};
use serde_json::Value;

const HEAD: &str = "data N { Z, S(prev: N) }
data T { Leaf, One(sub: T), Two(sub: T, more: T) }
predicate P(N) predicate Q(T) predicate R(N, N)
postulate spec pz { P(Z) }
postulate spec ps(n: N) { P(n) implies P(S(n)) }
postulate spec all(n: N) { P(n) }
function f(N) -> N
";

fn source(params: &str, says: &str, body: &str) -> String {
    format!("{HEAD}spec s({params}) {{ {says} }}\nproof s {{\n{body}\nclose }}")
}

fn run(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap() + 5)).unwrap()
}

#[track_caller]
fn checks(params: &str, says: &str, body: &str) -> Value {
    let doc = run(&source(params, says, body));
    assert_eq!(doc["checked"], true, "{body}\n{}", doc["error"]);
    doc
}

#[track_caller]
fn refused(params: &str, says: &str, body: &str, message: &str) {
    let doc = run(&source(params, says, body));
    assert_ne!(doc["checked"], true, "{body}");
    let error = doc["error"]["message"].as_str().unwrap();
    assert!(error.contains(message), "{body}\n{error}");
}

#[test]
fn a_proof_may_use_itself_at_a_part() {
    for body in [
        "match n { Z { P(n) by pz } S(k) { P(k) by s(k)\nP(n) by ps(k) } }",
        "match n { Z { P(n) by pz } S(_) { P(prev(n)) by s(prev(n))\nP(n) by ps(prev(n)) } }",
        "if n = Z { P(n) by pz }\nif not n = Z { P(prev(n)) by s(prev(n))\nP(n) by ps(prev(n)) }
         P(n) by n = Z or not n = Z",
    ] {
        checks("n: N", "P(n)", &format!("decreases n\n{body}"));
    }
    // The condition of the statement belongs to the use.
    let says = "R(n, n) implies P(n)";
    refused(
        "n: N",
        says,
        "decreases n\nassume R(n, n)\nmatch n { Z { P(n) by pz } S(k) { P(k) by s(k) } }",
        "s(k) needs R(k, k)",
    );
}

#[test]
fn known_equations_count() {
    checks(
        "n: N, m: N",
        "n = S(m) implies R(n, m) or P(m)",
        "decreases n
        assume n = S(m)
        m = S(Z) implies R(m, Z) or P(Z) by s(m, Z)
        P(m) by all(m)",
    );
    checks(
        "n: N",
        "P(n)",
        "decreases n
        if f(n) = n { if f(n) = S(Z) { P(Z) by s(Z) } }
        P(n) by all(n)",
    );
    checks(
        "t: T",
        "Q(t) or not Q(t)",
        "decreases t
        if not t = Leaf { Q(sub(t)) or not Q(sub(t)) by s(sub(t)) }",
    );
}

#[test]
fn nothing_else_is_smaller() {
    for (body, message) in [
        ("P(n) by s(n)", "`s(n)` needs something smaller"),
        ("P(prev(n)) by s(prev(n))", "needs something smaller"),
        (
            "if prev(n) is S { P(prev(prev(n))) by s(prev(prev(n))) }",
            "needs something smaller",
        ),
        ("P(Z) by s(Z)", "needs something smaller"),
        (
            "match n { Z { } S(k) { P(S(k)) by s(S(k)) } }",
            "needs something smaller",
        ),
        (
            "match n { Z { } S(k) { P(f(k)) by s(f(k)) } }",
            "needs something smaller",
        ),
        (
            "match S(n) { S(k) { P(k) by s(k) } }",
            "needs something smaller",
        ),
        (
            "match f(n) { Z { } S(k) { P(k) by s(k) } }",
            "needs something smaller",
        ),
    ] {
        refused("n: N", "P(n)", &format!("decreases n\n{body}"), message);
    }
    refused(
        "t: T",
        "Q(t)",
        "decreases t\nif not t = Leaf { Q(more(t)) by s(more(t)) }",
        "needs something smaller",
    );
    refused(
        "n: N",
        "P(n)",
        "match n { Z { } S(k) { P(k) by s(k) } }",
        "has no `decreases`",
    );
    refused(
        "n: N",
        "false",
        "decreases n\nmatch n { Z { } S(k) { false by s(k) } }",
        "Still need",
    );
}

#[test]
fn a_use_does_not_leave_the_branch_that_makes_it_smaller() {
    let body = "decreases n
        if n is S { P(prev(n)) by s(prev(n)) }
        P(prev(n)) by n is S";
    refused("n: N", "P(n)", body, "");
    let body = "decreases n
        if n is S { P(prev(n)) by s(prev(n))\nunrestrict P(prev(n)) }";
    refused("n: N", "P(n)", body, "");
}

#[test]
fn measures_compare_like_the_older_checker() {
    for (measure, call, fine) in [
        ("a", "k, b", true),
        ("a", "b, k", false),
        ("b", "k, b", false),
        ("b, a", "k, b", true),
        ("a, b", "k, S(S(b))", true),
        ("multiset(a, b)", "b, k", true),
        ("multiset(a, b)", "k, k", true),
        ("multiset(a, b)", "b, b", false),
        ("max(a, b)", "k, k", true),
        ("max(a, b)", "k, b", false),
        ("min(a, b)", "k, k", false),
        ("a rank 1", "a, b", false),
    ] {
        let body = format!(
            "decreases {measure}
            match a {{ Z {{ }} S(k) {{ P(k) or not P(k) by s({call}) }} }}"
        );
        let says = "P(a) or not P(a) or P(b)";
        let doc = run(&source("a: N, b: N", says, &body));
        let error = doc["error"]["message"].as_str().unwrap_or_default();
        assert_eq!(
            !error.contains("something smaller"),
            fine,
            "{measure}: {error}"
        );
    }
    let body = "decreases a\nmatch a { Z { } S(k) { R(b, k) by s(b, k) } }";
    refused(
        "a: N, b: N",
        "R(a, b)",
        body,
        "`decreases multiset(a, b)` would allow this use",
    );
}

#[test]
fn decreases_is_read_with_care() {
    for (body, message) in [
        ("P(n) by all(n)\ndecreases n", "must be the first line"),
        ("decreases m", "not an input"),
        ("decreases max()", "Name an input"),
        ("decreases n rank k", "Expected a number"),
        ("decrease n", "Write `decreases a`"),
        ("decreases n n", "Write `decreases a`"),
        ("decreases (n)", "Write `decreases a`"),
        ("decreases n\nP(n) by s(n) and pz", "`s` is a statement"),
        ("terminates nothing(n)", "No statement has the name"),
        ("terminates s(n, n)", "Expected 1 argument"),
        ("terminates s(Leaf)", "Expected N"),
    ] {
        refused("n: N", "P(n)", body, message);
    }
    let src = "sort X predicate decreases(X) predicate terminates(X)
        spec s(x: X) { decreases(x) implies decreases(x) or terminates(x) }
        proof s { assume decreases(x)\ndecreases(x) or terminates(x) by decreases(x)\nclose }";
    assert_eq!(run(src)["checked"], true);
}

#[test]
fn terminates_only_shows() {
    let body = "decreases n
        terminates s(n)
        match n { Z { P(n) by pz } S(k) {
            terminates s(k)
            terminates ps(k)
            P(k) by s(k)\nP(n) by ps(k) } }";
    let doc = checks("n: N", "P(n)", body);
    let shown = doc["scope"]["tree"]["terminates"].as_array().unwrap();
    let met: Vec<_> = shown
        .iter()
        .map(|one| one["met"].as_bool().unwrap())
        .collect();
    assert_eq!(met, [false, true, false]);
    assert!(
        shown[2]["message"]
            .as_str()
            .unwrap()
            .contains("not a use of `s`")
    );
    let src = source("n: N", "P(n)", body).replace("decreases n", "decreases multiset(n) rank 1");
    let tokens: Value = serde_json::from_str(&tokens_json(&src)).unwrap();
    assert_eq!(tokens["resolved"], true);
}

#[test]
fn terminates_counts_only_what_is_above() {
    for (body, met) in [
        ("terminates s(prev(n))\nassume n is S", false),
        ("assume n is S\nterminates s(prev(n))", true),
    ] {
        let body = format!("decreases n\n{body}\nnot n = Z by n is S");
        let doc = checks("n: N", "n is S implies not n = Z", &body);
        assert_eq!(doc["scope"]["tree"]["terminates"][0]["met"], met, "{body}");
    }
}

#[test]
fn an_open_branch_is_named() {
    let body = "decreases n\nmatch n { Z { } S(k) { false by s(k) } }";
    refused("n: N", "false", body, "The branch `Z` does not show it");
}
