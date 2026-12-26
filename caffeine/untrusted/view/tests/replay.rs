#![forbid(unsafe_code)]

use caffeine_view::{MAX_SOURCE_BYTES, check_source};
use serde_json::{Value, json};

const TWICE: &str = include_str!("../../../examples/twice.caf");

fn check(text: &str) -> Value {
    serde_json::from_str(&check_source(text, 0)).unwrap()
}

fn rejected(text: &str, why: &str) {
    let reply = check(text);
    assert_eq!(reply["checked"], false, "{text}");
    assert!(
        reply["error"]["message"].as_str().unwrap().contains(why),
        "{reply}"
    );
}

#[test]
fn assumption_must_be_exact_and_local() {
    rejected(&TWICE.replace("P(a) implies ", ""), "no implication");
    rejected(
        &TWICE.replace("assume P(a)", "assume P(f(a))"),
        "assume P(a)",
    );
    rejected(&TWICE.replace("assume P(a)", ""), "assume P(a)");
    rejected(
        &TWICE.replace("assume P(a)", "assume P(a)\n    assume P(a)"),
        "no implication",
    );
    let leak = format!(
        "{TWICE}\nspec leak(a: A) {{ P(a) implies P(f(a)) }}\nproof leak {{\nassume P(a)\ndone\n}}"
    );
    rejected(&leak, "Still need P(f(a))");
    let identity = "sort A\npredicate P(A)\nspec id(a: A) { P(a) implies P(a) }\nproof id {\nassume P(a)\ndone\n}";
    assert_eq!(check(identity)["checked"], true);
    let direct = identity.replace("assume P(a)", "P(a) or not P(a) by lem(P(a))");
    assert_eq!(check(&direct)["specs"][0]["postulates"], json!([]));
}

#[test]
fn exact_rank_and_sort_checks_precede_application() {
    for (src, why) in [
        (
            TWICE.replace("function f(A)", "function f(B)"),
            "Unknown sort",
        ),
        (
            TWICE.replace("sort A", "sort A\nsort A"),
            "Duplicate declaration",
        ),
        (
            TWICE.replace("predicate P(A)", "function P(A) -> A"),
            "Expected a predicate",
        ),
        (
            TWICE.replace("by step(a)", "by step(P(a))"),
            "found a predicate",
        ),
        (
            TWICE.replace("by step(a)", "by step(a, a)"),
            "Expected 1 argument",
        ),
        (
            TWICE.replace("by step(a)", "by step()"),
            "Expected 1 argument",
        ),
        (
            TWICE.replace("by step(a)", "by step(x)"),
            "Unknown parameter",
        ),
        (TWICE.replace("a: A", "a: A, a: A"), "already in use"),
        (TWICE.replace("a: A", "a: A, P: A"), "already in use"),
        (
            TWICE
                .replace("by step(a)", "by step(k())")
                .replace("sort A", "sort A\nsort B\nfunction k() -> B"),
            "Expected A, found B",
        ),
    ] {
        rejected(&src, why);
    }
}

#[test]
fn actual_arguments_are_substituted_simultaneously_in_order() {
    let src = "sort A
predicate R(A, A)
postulate spec flip(x: A, y: A) { R(x, y) implies R(y, x) }
spec other(x: A, y: A) { R(y, x) implies R(x, y) }
proof other {
    assume R(y, x)
    R(x, y) by flip(y, x)
    done
}";
    assert_eq!(check(src)["checked"], true);
    rejected(
        &src.replace("by flip(y, x)", "by flip(x, y)"),
        "concludes R(y, x)",
    );
    rejected(
        &src.replace("R(x, y) by", "R(x, x) by"),
        "concludes R(x, y)",
    );
}

#[test]
fn rule_must_have_a_justification_somewhere() {
    let src = TWICE.replace("postulate spec", "spec");
    let below = check(&format!("{src}\npostulate step"));
    assert_eq!(below["checked"], true, "{below}");
    rejected(&src, "Nothing stands behind `step`");
    let waits = check(&src);
    assert_eq!(waits["proofs"][0]["waits"], json!(["step"]));
    assert_eq!(waits["not_started"], json!(["step"]));
    rejected(
        &TWICE.replace("by step(a)", "by twice(a)"),
        "`twice` cannot be used in a proof of `twice`",
    );
    rejected(&TWICE.replace("by step(a)", "by steps(a)"), "No earlier");
    rejected(
        &format!("{TWICE}\npostulate twice"),
        "already has a justification",
    );
    rejected(
        &TWICE.replace("postulate spec", "postulate\nspec"),
        "on one line",
    );
    rejected(
        &TWICE.replace("postulate spec", "todo spec"),
        "Expected a declaration",
    );
    rejected(
        "predicate P()\npostulate spec p { P() }",
        "No proof submitted",
    );
}

#[test]
fn a_proof_can_be_an_earlier_rule_and_preserves_its_postulates() {
    let src = format!(
        "{TWICE}
spec four(y: A) {{ P(y) implies P(f(f(f(f(y))))) }}
proof four {{
    assume P(y)
    P(f(f(y))) by twice(y)
    P(f(f(f(f(y))))) by twice(f(f(y)))
    done
}}"
    );
    let reply = check(&src);
    assert_eq!(reply["checked"], true, "{reply}");
    assert_eq!(reply["specs"][1]["postulates"], json!(["step"]));
}

#[test]
fn nullary_rules_accept_an_implicit_empty_tuple() {
    let src = "predicate A()\npredicate B()\npostulate spec r { A() implies B() }
spec s { A() implies B() }\nproof s {\nassume A()\nB() by r()\ndone\n}";
    assert_eq!(check(src)["checked"], true);
    assert_eq!(check(&src.replace("by r()", "by r"))["checked"], true);
}

// Only the bytes of a file are limited, not its tokens.
#[test]
fn a_file_of_many_tokens_is_read() {
    let sorts: String = (0..5000).map(|at| format!("sort S{at} ")).collect();
    let source = format!("{sorts}{TWICE}");
    assert!(source.len() < MAX_SOURCE_BYTES);
    assert_eq!(check(&source)["checked"], true);
}

#[test]
fn bounded_reader_and_instance_limits_fail_without_acceptance() {
    rejected(&" ".repeat(MAX_SOURCE_BYTES + 1), "65536");
    let named = |bytes| {
        format!(
            "predicate P spec {0} {{ P implies P }} proof {0} {{ assume P\ndone }}",
            "n".repeat(bytes)
        )
    };
    rejected(&named(129), "128 bytes");
    assert_eq!(check(&named(128))["checked"], true);
    let nested = |n| format!("{}x{}", "f(".repeat(n), ")".repeat(n));
    rejected(
        &TWICE.replace("P(x)", &format!("P({})", nested(39))),
        "nesting",
    );
    let actual = "f(".repeat(35) + "a" + &")".repeat(35);
    let expensive = format!(
        "sort A\nfunction f(A) -> A\npredicate Q(A)\npredicate R({})
postulate spec repeat(x: A) {{ Q(x) implies R({}) }}
spec test(a: A) {{ Q(a) implies Q(f(a)) }}
proof test {{\nassume Q(a)\nQ(a) by repeat({actual})\ndone\n}}",
        vec!["A"; 1850].join(","),
        vec!["x"; 1850].join(",")
    );
    rejected(&expensive, "Instantiation limit");
}
