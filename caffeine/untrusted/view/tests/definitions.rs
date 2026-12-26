//! `def spec`, `match` and `if` in specs, and `by` with the name of a
//! definition. Whole examples stand under `tests/def-spec`,
//! `tests/gluing` and `tests/match`.
#![forbid(unsafe_code)]
use caffeine_view::{check_source, record_source, tokens_json};
use serde_json::{Value, json};
use std::path::Path;

const HEAD: &str = "data N { Z, S(prev: N) }
predicate R(N) predicate Q()
function g(N) -> N
";

fn run(src: &str) -> Value {
    let src = format!("{HEAD}{src}");
    serde_json::from_str(&check_source(&src, src.len())).unwrap()
}

#[track_caller]
fn checks(src: &str) -> Value {
    let doc = run(src);
    assert_eq!(doc["checked"], true, "{src}\n{}", doc["error"]);
    doc
}

#[track_caller]
fn refused(src: &str, message: &str) {
    let doc = run(src);
    assert_ne!(doc["checked"], true, "{src}");
    let error = doc["error"]["message"].as_str().unwrap();
    assert!(error.contains(message), "{src}\n{error}");
}

fn proof(params: &str, says: &str, body: &str) -> String {
    format!("spec s({params}) {{ {says} }} proof s {{ {body}\ndone }}")
}

/// Each line of `answers.txt` names a file with the first line of its answer.
#[test]
fn whole_examples_are_answered() {
    answered("def-spec", 226);
    answered("gluing", 52);
}

fn answered(folder: &str, count: usize) {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    let folder = tests.join(folder);
    let answers = std::fs::read_to_string(folder.join("answers.txt")).unwrap();
    assert_eq!(answers.lines().count(), count);
    for line in answers.lines() {
        let (name, wanted) = line.split_once(": ").unwrap();
        let source = std::fs::read_to_string(folder.join(name)).unwrap();
        let doc: Value = serde_json::from_str(&check_source(&source, 0)).unwrap();
        if wanted == "checked" {
            assert_eq!(doc["checked"], true, "{name}: {}", doc["error"]);
            continue;
        }
        let message = doc["error"]["message"].as_str();
        let message = message.unwrap_or_else(|| panic!("{name} is checked"));
        // The place and the status as the program prints them. A proof to copy
        // stands on lines of its own.
        let message = message.lines().next().unwrap();
        let above = &source[..doc["error"]["span"]["start"].as_u64().unwrap() as usize];
        let line = above.matches('\n').count() + 1;
        let column = above.rsplit('\n').next().unwrap().chars().count() + 1;
        let (place, said) = wanted.split_once(": ").unwrap();
        assert_eq!(place, format!("{line}:{column}"), "{name}: {message}");
        let (status, said) = said.split_once(": ").unwrap();
        assert_eq!(status.to_lowercase(), doc["status"], "{name}: {message}");
        assert_eq!(said, message, "{name}");
    }
}

#[test]
fn a_definition_says_what_its_lines_say() {
    let f = "function f(N) -> N";
    let p = "predicate P(N)";
    for (function, spec, says, body) in [
        (
            f,
            "f(n: N) { match n { Z { f(n) = Z } S(k) { f(n) = k } } }",
            "f(S(n)) = n",
            "f(S(n)) = n by f(S(n))",
        ),
        (
            f,
            "f(n: N) { match n { Z { } S(k) { f(n) = k } } }",
            "f(S(n)) = n",
            "f(S(n)) = n by f(S(n))",
        ),
        (
            "function f(N, N) -> N",
            "f(a: N, b: N) { f(b, a) = b }",
            "f(n, Z) = n",
            "f(n, Z) = n by f(Z, n)",
        ),
        ("function c -> N", "c { c = S(Z) }", "c is S", "c is S by c"),
        (
            p,
            "P(n: N) { match n { Z { not P(n) } S(_) { P(n) } } }",
            "P(n) implies n is S",
            "assume P(n)\nn is S by P(n)",
        ),
        (
            p,
            "P(n: N) { match n { Z { P(n) iff Q() } else { P(n) iff R(prev(n)) } } }",
            "R(n) implies P(S(n))",
            "assume R(n)\nP(S(n)) by P(S(n))",
        ),
        (
            p,
            "P(n: N) { if R(n) { P(n) iff Q() } else { not P(n) } }",
            "not R(n) implies not P(n)",
            "assume not R(n)\nnot P(n) by P(n)",
        ),
        (
            p,
            "P(n: N) { P(n) iff R(n) }",
            "P(n) or Q() implies R(n) or Q()",
            "assume P(n) or Q()\nR(n) or Q() by P(n) or Q()",
        ),
    ] {
        let source = format!("{function} def spec {spec} {}", proof("n: N", says, body));
        checks(&source);
    }
    let spec = "function f(N) -> N def spec f(n: N) { match n { Z { } S(k) { f(n) = k } } }";
    let wrong = proof("n: N", "f(Z) = Z", "f(Z) = Z by f(Z)");
    refused(&format!("{spec} {wrong}"), "f(Z) says nothing here");
}

#[test]
fn a_definition_must_be_readable() {
    let f = "function f(N) -> N def spec";
    for (def, message) in [
        ("f(n: N) { f(Z) = k }", "Unknown parameter `k`"),
        ("f(n: N) { f(Z) = n }", "`n` does not stand in `f(Z)`"),
        ("f(n: N) { f(S(n)) = Q() }", "Expected N"),
        ("f(n: N) { g(n) = n }", "also says what `g` is"),
        ("f(n: N) { f(n) }", "Expected a predicate"),
        ("f(n: N) { f(n, n) = n }", "Expected 1 argument"),
        ("f(n: N) { f(n) = prev(n) }", "is there only if `n is S`"),
        ("f(n: N) { }", "This spec says nothing"),
        ("f(n: N) { else { f(n) = n } }", "Expected"),
        ("f(n: N) { match n { else { f(n) = n } } }", "before `else`"),
        ("f(n: N, n: N) { f(n) = n }", "has other inputs"),
        ("f(Q: N) { f(Q) = Q }", "already in use"),
        ("f(n: N) { f(n) = n by s(n) }", "Expected the end of a line"),
        ("f(n: N) -> N { f(n) = n }", "Write `->` on the line"),
        (
            "f(n: N) decreases n { f(n) = n }",
            "Write `decreases` on the line",
        ),
        ("a(n: N) { S(n) = n }", "so this line is about `S`"),
    ] {
        refused(&format!("{f} {def}"), message);
    }
    refused("function f(n: N) -> N decreases m", "not an input");
    refused("function f(n: N, n: N) -> N", "Two inputs have the name");
    refused("def f(n: N) -> N { f(n) = n }", "Write `def spec`");
    refused("def P { }", "Write `def spec`");
    checks(
        "function f(N) -> N def spec f(m: N) { f(m) = m }
         function h(N) -> N def spec h(n: N) { if n is S { h(n) = prev(n) } else { } }",
    );
    // `def` is no reserved word.
    checks("predicate def(N) spec s(n: N) { def(n) implies def(n) } proof s { done }");
}

#[test]
fn a_definition_needs_no_proof_and_is_no_assumption() {
    let def = "function f(N) -> N def spec a(n: N) { f(n) = Z }";
    let doc = checks(&format!(
        "{def} {}",
        proof("n: N", "f(n) = Z", "f(n) = Z by a(n)")
    ));
    assert_eq!(doc["postulates"], json!([]));
    refused(
        &format!("{def} proof a {{ done }}"),
        "true by definition. There is nothing to prove",
    );
    refused(&format!("{def} postulate a"), "true by definition");
    let twice = "function f(N) -> N def spec f(n: N) { f(n) = Z } def spec f(n: N) { f(n) = Z }";
    refused(twice, "Two specs have the name `f`");
}

#[test]
fn lines_that_can_both_apply_must_agree() {
    let two = "function f(N, N) -> N";
    let one = "function f(N) -> N";
    let p = "predicate P(N)";
    for def in [
        format!(
            "{two} def spec x(b: N) {{ f(Z, b) = b }} def spec y(a: N) {{ f(a, Z) = a }}
             def spec z(a: N, b: N) {{ f(S(a), S(b)) = Z }}"
        ),
        format!("{one} def spec f(a: N) {{ if R(a) {{ f(a) = Z }} else {{ f(a) = a }} }}"),
        format!("{p} def spec x {{ P(Z) }} def spec y(a: N) {{ P(a) iff (R(a) or a = Z) }}"),
    ] {
        checks(&def);
    }
    for (def, message) in [
        (
            format!(
                "{two} def spec x(b: N) {{ f(Z, b) = Z }} def spec y(a: N) {{ f(a, Z) = S(Z) }}"
            ),
            "can both apply",
        ),
        (
            format!("{p} def spec x {{ P(Z) }} def spec y(a: N) {{ P(a) iff R(a) }}"),
            "can both apply",
        ),
        (
            format!("{p} def spec x {{ P(Z) }} def spec y(a: N) {{ not P(a) }}"),
            "true and false",
        ),
        // Neither line may be used to show that it agrees with the other.
        (
            format!("{one} def spec f(a: N) {{ f(a) = f(a)\nf(a) = Z }}"),
            "can both apply",
        ),
    ] {
        refused(&def, message);
    }
}

#[test]
fn every_input_without_an_answer_is_named() {
    let f = "function f(N) -> N";
    let gaps = |src: &str| checks(src)["defined"][0]["gaps"].clone();
    assert_eq!(
        gaps(&format!("{f} def spec a(k: N) {{ f(S(S(k))) = k }}")),
        json!(["`f(Z)`", "`f(S(Z))`"])
    );
    assert_eq!(
        gaps(&format!("{f} def spec a(n: N) {{ R(n) implies f(n) = n }}")),
        json!(["`f(_)` if `not R(n)`"])
    );
    // One name for all of a gap, and one for each gap.
    assert_eq!(
        gaps(&format!(
            "{f} def spec a(n: N) {{ R(n) and Q implies f(n) = n }}"
        )),
        json!(["`f(_)` if `not Q`", "`f(_)` if `not R(n)`"])
    );
    // Citing it there says so.
    let half = format!("{f} def spec a(n: N) {{ match n {{ Z {{ }} S(k) {{ f(n) = k }} }} }}");
    for (line, wanted) in [
        (
            "f(Z) = Z by a(Z)",
            "a(Z) says nothing here: it is only for Z is S",
        ),
        (
            "match n { Z { f(n) = Z by a(n) } S(k) { } }",
            "a(n) says nothing here: it is only for n is S",
        ),
    ] {
        refused(
            &format!("{half} {}", proof("n: N", "f(n) = f(n)", line)),
            wanted,
        );
    }
    refused(
        &format!("{f} def spec a(n: N) {{ match n {{ S(k) {{ f(n) = k }} }} }}"),
        "These branches leave something out",
    );
    let open = format!("{f} def spec a(n: N) {{ match n {{ Z {{ }} S(k) {{ f(n) = k }} }} }}");
    let doc = checks(&open);
    assert_eq!(doc["defined"][0]["gaps"], json!(["`f(Z)`"]));
    // Another spec answers what this one leaves open.
    let doc = checks(&format!("{open} def spec b {{ f(Z) = Z }}"));
    assert_eq!(doc["defined"][0]["by"], json!(["a", "b"]));
    assert_eq!(doc["defined"][0]["gaps"], json!([]));
    // Too many conditions to go through: that is no gap yet.
    let names: Vec<_> = (0..13).map(|at| format!("A{at}")).collect();
    let conditions = names.join(" and ");
    let doc = checks(&format!(
        "predicate {} {f} def spec a(n: N) {{ if {conditions} {{ f(n) = n }} else {{ }} }}",
        names.join(" predicate ")
    ));
    assert_eq!(doc["defined"][0]["unsure"].as_array().unwrap().len(), 1);
    let gaps = doc["defined"][0]["gaps"].as_array().unwrap();
    assert!(
        gaps.iter()
            .all(|gap| gap.as_str().unwrap().contains("not A"))
    );
    // What is left out may stand where nothing was read.
    refused(
        &format!("{f} def spec a {{ f(Z) = Z }}\ndef"),
        "Expected a declaration",
    );
    refused("predicate P(", "Expected");
    // More inputs than anyone has names for.
    let many = vec!["N"; 20].join(", ");
    let names: Vec<_> = (0..20).map(|at| format!("a{at}: N")).collect();
    let args: Vec<_> = (0..20).map(|at| format!("a{at}")).collect();
    checks(&format!(
        "function f({many}) -> N def spec a({}) {{ f({}) = a19 }}",
        names.join(", "),
        args.join(", ")
    ));
}

#[test]
fn a_definition_uses_itself_only_at_smaller_values() {
    let f = "function f(N) -> N def spec";
    let more = |measure: &str| format!("function f(a: N, b: N) -> N decreases {measure} def spec");
    let open = "else { }";
    for def in [
        format!("{f} f(n: N) {{ match n {{ Z {{ f(n) = Z }} S(k) {{ f(n) = S(f(k)) }} }} }}"),
        format!(
            "{f} a(k: N) {{ f(S(S(k))) = f(S(k)) }} def spec b {{ f(Z) = Z }} def spec c {{ f(S(Z)) = Z }}"
        ),
        format!("{f} f(n: N) {{ if n is S {{ f(n) = f(prev(n)) }} {open} }}"),
        format!(
            "{} f(a: N, b: N) {{ match a, b {{ S(k), S(m) {{ f(a, b) = f(k, f(a, m)) }} {open} }} }}",
            more("a, b")
        ),
        format!(
            "{} f(a: N, b: N) {{ match a, b {{ S(k), S(m) {{ f(a, b) = f(m, k) }} {open} }} }}",
            more("min(a, b)")
        ),
        format!(
            "{} f(a: N, b: N) {{ match a, b {{ S(k), S(m) {{ f(a, b) = f(m, m) }} else {{ f(a, b) = a }} }} }}",
            more("max(a, b)")
        ),
        format!(
            "{f} f(n: N) {{ match n {{ Z {{ }} S(k) {{ f(n) = h(k) }} }} }} function h(N) -> N def spec h(n: N) {{ match n {{ Z {{ }} S(k) {{ h(n) = f(k) }} }} }}"
        ),
        "function f(n: N) -> N decreases n rank 1 def spec f(n: N) { f(n) = h(n) } function h(n: N) -> N decreases n rank 0 def spec h(n: N) { match n { Z { } S(k) { h(n) = f(k) } } }".into(),
    ] {
        checks(&def);
    }
    let under =
        |says: &str| format!("{f} f(n: N) {{ match n {{ Z {{ f(n) = Z }} S(k) {{ {says} }} }} }}");
    let p = |says: &str| {
        format!("predicate P(N) def spec P(n: N) {{ match n {{ Z {{ }} S(k) {{ {says} }} }} }}")
    };
    for (def, message) in [
        (format!("{f} f(n: N) {{ f(n) = f(n) }}"), "`f` uses itself"),
        (under("f(n) = f(S(k))"), "needs something smaller"),
        (under("f(n) = f(f(k))"), "`f(f(k))` needs"),
        (p("P(n) iff not P(S(k))"), "needs something smaller"),
        (p("P(S(k)) implies P(n)"), "needs something smaller"),
        (
            format!(
                "{} f(a: N, b: N) {{ match a {{ Z {{ }} S(k) {{ f(a, b) = f(b, k) }} }} }}",
                more("a")
            ),
            "multiset(a, b)",
        ),
        (
            format!(
                "{f} f(n: N) {{ match n {{ Z {{ }} S(k) {{ f(n) = h(k) }} }} }}\nfunction h(N) -> N def spec h(n: N) {{ match n {{ Z {{ }} S(k) {{ h(n) = f(S(k)) }} }} }}"
            ),
            "h uses f (line 5), f uses h (line 4)",
        ),
        (
            format!(
                "{f} f(n: N) {{ f(n) = h(n) }} function h(N) -> N def spec h(n: N) {{ h(n) = f(n) }}"
            ),
            "use each other",
        ),
        (
            "function c -> N def spec c { c = c }".into(),
            "it has no inputs",
        ),
        (
            "function c -> N function d -> N def spec c { c = d } def spec d { d = c }".into(),
            "it has no inputs",
        ),
    ] {
        refused(&def, message);
    }
}

#[test]
fn a_reason_with_a_defined_predicate_counts_its_lines() {
    let held =
        "predicate H(N) def spec H(n: N) { match n { Z { not H(n) } S(k) { H(n) iff R(k) } } }";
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
    let src = "sort T predicate R(T) predicate P(T) def spec P(x: T) { P(x) iff not R(x) }
        spec s(x: T) { P(x) implies not R(x) }
        proof s { assume P(x)\nnot R(x) by P(x)\ndone }";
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
        "{} def spec f(n: N) {{ f(n) = h(n) }} function f(N) -> N
         def spec h(n: N) {{ h(n) = Z }} function h(N) -> N",
        proof("n: N", "f(n) = Z", "f(n) = h(n) by f(n)\nf(n) = Z by h(n)")
    ));
}

#[test]
fn a_test_inside_the_answer_counts() {
    let p = "predicate P(a: N) decreases a def spec P(a: N)";
    for says in [
        "a = Z or (a is S and P(prev(a)))",
        "(P(prev(a)) and a is S) or a = Z",
        "a is S implies P(prev(a))",
        "a = Z or P(prev(a))",
        "not (a = Z or not P(prev(a)))",
        "P(g(a)) and a = S(g(a))",
    ] {
        checks(&format!("{p} {{ P(a) iff ({says}) }}"));
    }
    // What another definition gives is known before.
    let f = "function f(N) -> N def spec f(a: N) { match a { Z { f(a) = Z } S(k) { f(a) = k } } }";
    checks(&format!("{f} {p} {{ P(a) iff (P(f(a)) and a = S(f(a))) }}"));
    for says in [
        "a = Z or P(a)",
        "a is S and P(g(a))",
        "a is S or P(g(a))",
        "(P(a) and Q()) and (a = S(g(a)) and P(g(a)))",
        // Each side would need the other first.
        "(P(g(a)) and a = S(h(a))) and (P(h(a)) and a = S(g(a)))",
        "a = S(g(a)) iff P(g(a))",
    ] {
        let src = format!("function h(N) -> N {p} {{ P(a) iff ({says}) }}");
        refused(&src, "needs something smaller");
    }
}

#[test]
fn a_file_of_definitions_says_so() {
    let doc = run(
        "function f(N) -> N def spec f(n: N) { f(n) = n } function c -> N def spec c { c = Z }
         predicate P(N) def spec never(n: N) { if n = Z and n is S { P(n) } else { } }",
    );
    assert_eq!(doc["definitions"], json!(["c", "f"]));
    assert_eq!(doc["defined"][0]["idle"], json!(["never"]));
}

// Both messages are for the change only, and can go with the words.
#[test]
fn old_words_name_the_new_ones() {
    refused("def f(n: N) -> N { f(n) = n }", "Write `def spec`");
    let old = "postulate spec q { Q() } spec s { Q() } proof s { Q() by q()\nclose }";
    refused(old, "Write `done`");
    checks(&old.replace("close", "done"));
}

// Parentheses around a block change nothing: not its empty branches, not
// what is supposed there, and not where a mistake is.
#[test]
fn parentheses_around_a_block_change_nothing() {
    let head = "function f(N) -> N\ndef spec f(n: N) {\n";
    let open = "match n {\n Z { }\n S(k) { f(n) = k }\n}";
    let under = "match n { Z { f(n) = Z } }";
    let wrong = "match n {\n Z { f(n) = Z }\n S(k) { f(n) = k }\n}\n f(Z) = S(Z)";
    let bare = "match n {\n Z { }\n S(k) { }\n}\n f(n) = n";
    for (before, block, after) in [
        ("", open, ""),
        ("", open, "\n f(S(Z)) = Z"),
        ("n = Z implies ", under, "\n not n = Z implies f(n) = Z"),
        (
            "R(n) implies n = Z implies ",
            under,
            "\n not (R(n) and n = Z) implies f(n) = Z",
        ),
        ("", wrong.split_once("\n f(Z)").unwrap().0, "\n f(Z) = S(Z)"),
        (
            "R(n) implies ",
            bare.split_once("\n f(n)").unwrap().0,
            "\n f(n) = n",
        ),
    ] {
        let plain = run(&format!("{head}{before}{block}{after}\n}}"));
        for [left, right] in [["(", ")"], ["((", "))"]] {
            let src = format!("{head}{before}{left}{block}{right}{after}\n}}");
            let doc = run(&src);
            assert_eq!(doc["defined"], plain["defined"], "{src}\n{doc}");
            let said = |doc: &Value| doc["error"]["message"].clone();
            assert_eq!(said(&doc), said(&plain), "{src}");
        }
    }
    refused(
        "predicate P function f(N) -> N def spec f(n: N) { P match n { Z { f(n) = Z } else { } } }",
        "Expected the end of a line",
    );
    // Under `not` an empty branch leaves nothing open.
    let doc = checks(&format!(
        "{head} not (match n {{ Z {{ }} S(k) {{ R(k) }} }}) implies f(n) = n\n}}"
    ));
    let gaps = doc["defined"][0]["gaps"].as_array().unwrap();
    assert_eq!(gaps.len(), 2);
}
