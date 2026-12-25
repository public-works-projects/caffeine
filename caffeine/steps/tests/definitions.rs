//! `def` and `by f(..)`. Whole examples stand under `match/`.
#![forbid(unsafe_code)]
use caffeine_steps::{check_source, record_source, tokens_json};
use serde_json::Value;

const HEAD: &str = "data N { Z, S(prev: N) }
predicate R(N) predicate Q()
function g(N) -> N
";

fn run(src: &str) -> Value {
    let src = format!("{HEAD}{src}");
    serde_json::from_str(&check_source(&src, src.len())).unwrap()
}

#[track_caller]
fn checks(src: &str) {
    let doc = run(src);
    assert_eq!(doc["checked"], true, "{src}\n{}", doc["error"]);
}

#[track_caller]
fn refused(src: &str, message: &str) {
    let doc = run(src);
    assert_ne!(doc["checked"], true, "{src}");
    let error = doc["error"]["message"].as_str().unwrap();
    assert!(error.contains(message), "{src}\n{error}");
}

fn proof(params: &str, says: &str, body: &str) -> String {
    format!("spec s({params}) {{ {says} }} proof s {{ {body}\nclose }}")
}

#[test]
fn a_definition_says_what_its_lines_say() {
    for (def, says, body) in [
        (
            "def f(n: N) -> N { f(Z) = Z f(S(k)) = k }",
            "f(S(n)) = n",
            "f(S(n)) = n by f(S(n))",
        ),
        (
            "def f(n: N) -> N { f(S(k)) = k }",
            "f(S(n)) = n",
            "f(S(n)) = n by f(S(n))",
        ),
        (
            "def f(a: N, b: N) -> N { f(b, a) = b }",
            "f(n, Z) = n",
            "f(n, Z) = n by f(n, Z)",
        ),
        ("def c -> N { c = S(Z) }", "c is S", "c is S by c"),
        (
            "def P(n: N) { not P(Z) P(S(_)) }",
            "P(n) implies n is S",
            "assume P(n)\nn is S by P(n)",
        ),
        (
            "def P(n: N) { P(Z) iff Q() else P(k) iff R(k) }",
            "R(S(n)) implies P(S(n))",
            "assume R(S(n))\nP(S(n)) by P(S(n))",
        ),
        (
            "def P(n: N) { R(n) implies (P(n) iff Q()) else not P(n) }",
            "not R(n) implies not P(n)",
            "assume not R(n)\nnot P(n) by P(n)",
        ),
        (
            "def P(n: N) { P(n) iff R(n) }",
            "P(n) or Q() implies R(n) or Q()",
            "assume P(n) or Q()\nR(n) or Q() by P(n) or Q()",
        ),
    ] {
        checks(&format!("{def} {}", proof("n: N", says, body)));
    }
    let body = "f(Z) = Z by f(Z)";
    refused(
        &format!(
            "def f(n: N) -> N {{ f(S(k)) = k }} {}",
            proof("n: N", "f(Z) = Z", body)
        ),
        "does not give",
    );
}

#[test]
fn a_definition_must_be_readable() {
    for (def, message) in [
        ("def f(n: N) -> N { f(Z) = k }", "means nothing here"),
        ("def f(n: N) -> N { f(Z) = n }", "means nothing here"),
        ("def f(n: N) -> N { f(S(k)) = Q() }", "Expected N"),
        (
            "def f(n: N) -> N { g(n) = n }",
            "Every line must say what `f` is",
        ),
        (
            "def f(n: N) -> N { f(n) }",
            "Every line must say what `f` is",
        ),
        (
            "def P(n: N) { P(n) = n }",
            "Every line must say what `P` is",
        ),
        ("def f(n: N) -> N { f(n, n) = n }", "has 1 inputs"),
        ("def f(n: N) -> N { f(S(n)) = S(m) }", "`m` means nothing"),
        (
            "def f(n: N) -> N { f(m) = prev(m) }",
            "is there only if `m is S`",
        ),
        ("def f(n: N) -> N { }", "Say what `f` is"),
        ("def f(n: N) -> N { else f(n) = n }", "before `else`"),
        (
            "def f(n: N) -> N { f(Z) = Z else f(n) = n f(S(k)) = k }",
            "needs `else`",
        ),
        ("def f(n: N, n: N) -> N { f(a, b) = a }", "already in use"),
        ("def f(Q: N) -> N { f(a) = a }", "already in use"),
        ("def f(n: N) -> N { f(n) = n by s(n) }", "takes no reason"),
        ("def f(n: N) -> N decreases m { f(n) = n }", "not an input"),
        ("def Z(n: N) -> N { Z(n) = n }", "Duplicate"),
    ] {
        refused(def, message);
    }
    checks("def f(n: N) -> N { f(m) = m } def h(n: N) -> N { n is S implies h(n) = prev(n) }");
}

#[test]
fn lines_that_can_both_apply_must_agree() {
    checks("def f(a: N, b: N) -> N { f(Z, b) = b f(a, Z) = a }");
    checks("def f(a: N) -> N { R(a) implies f(a) = Z not R(a) implies f(a) = a }");
    checks("def P(a: N) { P(Z) P(a) iff (R(a) or a = Z) }");
    refused(
        "def f(a: N, b: N) -> N { f(Z, b) = Z f(a, Z) = S(Z) }",
        "can both apply",
    );
    refused("def P(a: N) { P(Z) P(a) iff R(a) }", "can both apply");
    refused("def P(a: N) { P(Z) not P(a) }", "true and false");
    // Neither line may be used to show that it agrees with the other.
    refused(
        "def f(a: N) -> N { f(a) = f(a) f(a) = Z }",
        "can both apply",
    );
}

#[test]
fn a_definition_uses_itself_only_at_smaller_values() {
    for def in [
        "def f(n: N) -> N { f(Z) = Z f(S(k)) = S(f(k)) }",
        "def f(n: N) -> N { f(Z) = Z f(S(S(k))) = f(S(k)) f(S(Z)) = Z }",
        "def f(n: N) -> N decreases n { n is S implies f(n) = f(prev(n)) }",
        "def f(a: N, b: N) -> N decreases a, b { f(S(a), S(b)) = f(a, f(S(a), b)) }",
        "def f(a: N, b: N) -> N decreases min(a, b) { f(S(a), S(b)) = f(b, a) }",
        "def f(a: N, b: N) -> N decreases max(a, b) { f(S(a), S(b)) = f(b, b) else f(a, b) = a }",
        "def f(n: N) -> N { f(S(k)) = h(k) } def h(n: N) -> N { h(S(k)) = f(k) }",
        "def f(n: N) -> N decreases n rank 1 { f(n) = h(n) }
         def h(n: N) -> N decreases n rank 0 { h(S(k)) = f(k) }",
    ] {
        checks(def);
    }
    for (def, message) in [
        ("def f(n: N) -> N { f(n) = f(n) }", "`f` uses itself"),
        (
            "def f(n: N) -> N { f(S(k)) = f(S(k)) }",
            "needs something smaller",
        ),
        (
            "def f(n: N) -> N { f(Z) = Z f(S(k)) = f(f(k)) }",
            "`f(f(k))` needs",
        ),
        (
            "def P(n: N) { P(S(k)) iff not P(S(k)) }",
            "needs something smaller",
        ),
        (
            "def P(n: N) { P(S(k)) implies P(S(k)) }",
            "needs something smaller",
        ),
        (
            "def f(a: N, b: N) -> N decreases a { f(S(a), b) = f(b, a) }",
            "multiset(a, b)",
        ),
        (
            "def f(n: N) -> N { f(S(k)) = h(k) } def h(n: N) -> N { h(S(k)) = f(S(k)) }",
            "h uses f (line 4), f uses h (line 4)",
        ),
        (
            "def f(n: N) -> N { n = S(m) and R(f(m)) implies f(n) = m }",
            "`m` means nothing",
        ),
        (
            "def f(n: N) -> N { f(n) = h(n) } def h(n: N) -> N { h(n) = f(n) }",
            "use each other",
        ),
        (
            "def f(n: N) -> N decreases g { f(S(k)) = f(k) }",
            "not an input",
        ),
    ] {
        refused(def, message);
    }
}

#[test]
fn a_reason_with_a_defined_predicate_counts_its_lines() {
    let held = "def H(n: N) { not H(Z) H(S(k)) iff R(k) }";
    for (says, body) in [
        (
            "R(n) implies H(S(n))",
            "assume R(n)\nH(S(n)) by R(n) and H(S(n))",
        ),
        ("not H(Z) or Q()", "not H(Z) or Q() by not H(Z)"),
        ("H(S(n)) implies R(n)", "assume H(S(n))\nR(n) by H(S(n))"),
    ] {
        checks(&format!("{held} {}", proof("n: N", says, body)));
    }
    for (says, body, message) in [
        ("H(n) or Q()", "H(n) or Q() by H(n)", "is not known here"),
        (
            "R(n) or Q()",
            "R(n) or Q() by H(S(n)) and Q()",
            "Still need",
        ),
        (
            "R(n) implies R(n)",
            "assume R(n)\nR(n) by H(n)",
            "plays no part",
        ),
        (
            "H(n) implies R(n)",
            "assume H(n)\nR(n) by H(n)",
            "do not give",
        ),
        ("n = n", "n = n by def H(n)", "without `def`"),
    ] {
        refused(&format!("{held} {}", proof("n: N", says, body)), message);
    }
}

#[test]
fn a_file_with_definitions_needs_no_data() {
    let src = "sort T predicate R(T) def P(x: T) { P(x) iff not R(x) }
        spec s(x: T) { P(x) implies not R(x) }
        proof s { assume P(x)\nnot R(x) by P(x)\nclose }";
    let doc: Value = serde_json::from_str(&check_source(src, src.len())).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    assert_eq!(doc["can_suggest"], false);
    assert!(record_source(src).unwrap_err().contains("definitions"));
    let tokens: Value = serde_json::from_str(&tokens_json(src)).unwrap();
    assert_eq!(tokens["resolved"], true, "{tokens}");
}

#[test]
fn definitions_can_stand_below_their_use() {
    checks(&format!(
        "{} def f(n: N) -> N {{ f(n) = h(n) }} def h(n: N) -> N {{ h(n) = Z }}",
        proof("n: N", "f(n) = Z", "f(n) = h(n) by f(n)\nf(n) = Z by h(n)")
    ));
}

#[test]
fn a_test_inside_the_answer_counts() {
    for says in [
        "a = Z or (a is S and P(prev(a)))",
        "(P(prev(a)) and a is S) or a = Z",
        "a is S implies P(prev(a))",
        "a = Z or P(prev(a))",
        "not (a = Z or not P(prev(a)))",
        "P(g(a)) and a = S(g(a))",
    ] {
        checks(&format!("def P(a: N) decreases a {{ P(a) iff ({says}) }}"));
    }
    // What another definition gives is known before.
    let f = "def f(a: N) -> N { f(Z) = Z f(S(k)) = k }";
    checks(&format!(
        "{f} def P(a: N) decreases a {{ P(a) iff (P(f(a)) and a = S(f(a))) }}"
    ));
    for says in [
        "a = Z or P(a)",
        "a is S and P(g(a))",
        "a is S or P(g(a))",
        "(P(a) and Q()) and (a = S(g(a)) and P(g(a)))",
        // Each side would need the other first.
        "(P(g(a)) and a = S(h(a))) and (P(h(a)) and a = S(g(a)))",
        "a = S(g(a)) iff P(g(a))",
    ] {
        let src = format!("function h(N) -> N def P(a: N) decreases a {{ P(a) iff ({says}) }}");
        refused(&src, "needs something smaller");
    }
}

#[test]
fn a_name_without_inputs_never_uses_itself() {
    refused("def c -> N { c = c }", "it has no inputs");
    refused(
        "def c -> N { c = d } def d -> N { d = c }",
        "it has no inputs",
    );
}

#[test]
fn a_file_of_definitions_says_so() {
    let doc = run("def f(n: N) -> N { f(Z) = Z } def c -> N { c = Z }");
    assert_eq!(doc["definitions"], serde_json::json!(["c", "f"]));
}
