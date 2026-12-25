#![forbid(unsafe_code)]
//! Equality inside the forcing.
use caffeine_steps::check_source;
use serde_json::{Value, json};
use std::fmt::Write;

const HEAD: &str = "sort T
function f(T) -> T
predicate P(T)
predicate Q(T)
predicate R(T, T)
";

// Suppose the first formulas, then write `claim by reason`.
fn line(suppose: &[&str], claim: &str, reason: &str) -> Value {
    let args = "a: T, b: T, c: T, d: T";
    let mut src = HEAD.to_owned();
    for (i, row) in suppose.iter().enumerate() {
        writeln!(src, "postulate spec r{i}({args}) {{ {row} }}").unwrap();
    }
    writeln!(src, "spec t({args}) {{ {claim} }}\nproof t {{").unwrap();
    for (i, row) in suppose.iter().enumerate() {
        writeln!(src, "{row} by r{i}(a, b, c, d)").unwrap();
    }
    writeln!(src, "{claim} by {reason}\nclose }}").unwrap();
    serde_json::from_str(&check_source(&src, src.rfind("close").unwrap())).unwrap()
}

fn message(doc: &Value) -> &str {
    doc["error"]["message"].as_str().unwrap_or("")
}

#[test]
fn congruence_reaches_through_terms_and_chains() {
    for (rows, claim, reason) in [
        (&["a = b", "b = c", "P(a)"][..], "P(c)", "a = b"),
        (&["a = b", "P(f(f(a)))"], "P(f(f(b)))", "a = b"),
        (&["a = b", "R(a, a)"], "R(b, b)", "R(a, a)"),
        (&["a = b", "f(b) = c"], "f(a) = c", "a = b"),
        (&["P(a) implies a = b", "P(a)", "Q(a)"], "Q(b)", "P(a)"),
        (
            &["a = b or a = c", "P(a)", "b = c"],
            "P(b)",
            "a = b or a = c",
        ),
    ] {
        let doc = line(rows, claim, reason);
        assert_eq!(doc["checked"], true, "{claim} by {reason}: {doc}");
    }
}

#[test]
fn a_difference_refutes_the_equation() {
    for (rows, claim, reason) in [
        (&["P(a)", "not P(b)"][..], "not a = b", "P(a)"),
        (&["not f(a) = f(b)"], "not a = b", "not f(a) = f(b)"),
        (&["R(a, c)", "not R(b, d)", "c = d"], "not a = b", "c = d"),
    ] {
        let doc = line(rows, claim, reason);
        assert_eq!(doc["checked"], true, "{claim} by {reason}: {doc}");
    }
    assert_eq!(
        line(&["P(a)", "not Q(b)"], "not a = b", "P(a)")["status"],
        "open"
    );
}

#[test]
fn a_citation_off_the_path_plays_no_part() {
    for (rows, claim, reason) in [
        (&["a = b", "c = d", "P(a)"][..], "P(b)", "c = d"),
        // A side branch at b. The way to it and back repeats b.
        (&["a = b", "b = c", "P(a)"], "P(b)", "b = c"),
        (&["a = b", "P(a)"], "a = a", "a = b"),
        (&["a = a", "P(a)"], "b = b", "a = a"),
    ] {
        let doc = line(rows, claim, reason);
        assert_eq!(doc["status"], "open", "{claim} by {reason}: {doc}");
        assert!(message(&doc).contains("plays no part"), "{doc}");
    }
}

#[test]
fn either_of_two_routes_may_be_cited() {
    let rows = ["a = b", "b = d", "a = c", "c = d", "P(a)"];
    for reason in rows {
        assert_eq!(line(&rows, "P(d)", reason)["checked"], true, "{reason}");
    }
}

#[test]
fn an_identity_is_cited_only_where_it_is_written() {
    let src = |lines: &str| {
        let src = format!("{HEAD}spec t(a: T, b: T) {{ a = a }} proof t {{\n{lines}\nclose }}");
        serde_json::from_str::<Value>(&check_source(&src, src.rfind("close").unwrap())).unwrap()
    };
    assert_eq!(src("a = a by a = a")["status"], "open");
    let doc = src("a = a by refl\na = a by a = a");
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(src("b = b by refl\na = a by b = b")["status"], "open");
    // A supposition states its parts too.
    let supposed = format!(
        "{HEAD}spec t(a: T) {{ (a = a and P(a)) implies a = a }}
proof t {{\nassume a = a and P(a)\na = a by a = a\nclose }}"
    );
    let doc: Value =
        serde_json::from_str(&check_source(&supposed, supposed.rfind("close").unwrap())).unwrap();
    assert_eq!(doc["checked"], true, "{doc}");
}

#[test]
fn an_equation_stays_inside_its_supposition() {
    let src = format!(
        "{HEAD}postulate spec p(x: T) {{ P(x) }}
spec t(a: T, b: T) {{ (a = b implies Q(a)) and Q(b) }}
postulate spec q(x: T) {{ Q(x) }}
proof t {{
    Q(a) by q(a)
    if a = b {{ Q(b) by a = b }}
    Q(b) by Q(a)
    close
}}"
    );
    let doc: Value =
        serde_json::from_str(&check_source(&src, src.rfind("close").unwrap())).unwrap();
    assert_eq!(doc["status"], "open", "{doc}");
    let line = src.rfind("Q(b) by Q(a)").unwrap();
    assert!(doc["error"]["span"]["start"].as_u64().unwrap() as usize >= line);
}

#[test]
fn the_rows_used_are_named() {
    let doc = line(&["a = b", "c = d", "b = c", "P(a)"], "P(c)", "a = b");
    assert_eq!(doc["checked"], true, "{doc}");
    let last = doc["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(last["cited"], json!([0]));
    assert_eq!(last["partners"], json!([[2], [3]]));
}

// The owner's gate: many one-swap lines under one supposition that holds
// every equation.
#[test]
fn eighty_swaps_under_one_supposition() {
    let n = 80;
    let mut src = String::from("sort T\npredicate P(T)\n");
    let args: Vec<_> = (0..=n).map(|i| format!("c{i}: T")).collect();
    let equations: Vec<_> = (0..n).map(|i| format!("c{i} = c{}", i + 1)).collect();
    writeln!(src, "spec t({}) {{", args.join(", ")).unwrap();
    writeln!(
        src,
        "P(c0) and {} implies P(c{n}) }}",
        equations.join(" and ")
    )
    .unwrap();
    writeln!(
        src,
        "proof t {{ assume P(c0) and {}",
        equations.join(" and ")
    )
    .unwrap();
    for (i, equation) in equations.iter().enumerate() {
        writeln!(src, "P(c{}) by {equation}", i + 1).unwrap();
    }
    src.push_str("close }");
    let doc: Value =
        serde_json::from_str(&check_source(&src, src.rfind("close").unwrap())).unwrap();
    assert_eq!(doc["checked"], true, "{}", message(&doc));
}

// Other equations already join both sides. The cited one still takes part,
// inside a term and between terms that are equal by their arguments.
#[test]
fn a_cited_equation_counts_beside_other_ways_to_the_claim() {
    for (rows, claim, reason) in [
        (
            &["a = c", "R(a, a)", "f(a) = f(c)"][..],
            "f(f(a)) = f(f(c))",
            "f(a) = f(c)",
        ),
        (
            &["a = b", "a = c", "a = d", "f(f(a)) = f(f(b))"],
            "f(f(c)) = f(f(d))",
            "f(f(a)) = f(f(b))",
        ),
    ] {
        let doc = line(rows, claim, reason);
        assert_eq!(doc["status"], "checked", "{claim}: {}", message(&doc));
    }
    // An identity says nothing, and neither does a second way round.
    let idle = line(&["a = a", "b = a"], "a = b", "a = a");
    assert_eq!(idle["status"], "open");
    assert!(message(&idle).contains("plays no part"), "{idle}");
}
