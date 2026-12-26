//! `Int`, numerals and signs: how they are read, their types, and the lines
//! that calculate. Whole examples stand in tests/numbers.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::Value;

fn run(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.len())).unwrap()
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

fn says(formula: &str) -> String {
    format!(
        "function f(Int) -> Int predicate P(Int)
spec s(a: Int, b: Int) {{ {formula} implies {formula} }}
proof s {{ assume {formula}\ndone }}"
    )
}

#[test]
fn signs_and_numerals_are_terms() {
    for formula in [
        "a + 1 = b*a - 3^2",
        "a <= b and b < a^2 and not a >= -b",
        "(a + b)*2 > f(a - 1) or P((a + 1)*b)",
        "(a = b or a < b)",
        "P(f(-1))",
    ] {
        checks(&says(formula));
    }
    // Equal terms are equal as written, also below a sign.
    checks(
        "spec s(a: Int, b: Int) { a = b implies a + 1 = b + 1 }
proof s { assume a = b\na + 1 = b + 1 by a = b\ndone }",
    );
}

fn line(line: &str) -> String {
    format!("spec s(a: Int, b: Int) {{ {line} }} proof s {{ {line} by numbers\ndone }}")
}

#[test]
fn calculating_needs_a_line() {
    for formula in ["1 + 1 = 2", "a + b = b + a", "a <= a", "not 1 = 2"] {
        checks(&line(formula));
        let src = format!("spec s(a: Int, b: Int) {{ {formula} }} proof s {{ done }}");
        refused(&src, "Still need");
    }
    refused(&line("a <= b"), "Calculating alone does not give a <= b");
    refused(&line("1 = 2"), "It is false");
}

#[test]
fn a_fact_must_be_known_and_named() {
    let of = |by: &str| {
        format!(
            "spec s(a: Int) {{ a >= 1 implies 2*a >= 2 }} proof s {{ assume a >= 1\n2*a >= 2 by {by}\ndone }}"
        )
    };
    checks(&of("a >= 1"));
    checks(&of("multiplying a >= 1 by 2"));
    refused(&of("numbers"), "`a >= 1` is known here but not named");
    refused(&of("a >= 2"), "`a >= 2` is not known here");
    // It holds in one branch only.
    refused(
        "spec s(a: Int) { a >= 1 } proof s { if a >= 1 { a >= 1 by a >= 1 } else { a <= 0 by not a >= 1 }
a + 1 >= 2 by a >= 1
done }",
        "",
    );
}

#[test]
fn the_words_stay_names_where_they_are_declared() {
    checks(
        "predicate multiplying() spec s() { multiplying implies multiplying }
proof s { assume multiplying\nmultiplying by multiplying\ndone }",
    );
    refused(
        "predicate numbers() spec s(a: Int) { numbers }",
        "Rename `numbers`",
    );
    checks(
        "sort Int predicate numbers() spec s() { numbers implies numbers } proof s { assume numbers\ndone }",
    );
}

#[test]
fn types_are_asked() {
    let of = |formula: &str| {
        format!("sort T predicate P(T) spec s(a: Int, t: T) {{ {formula} }} proof s {{ done }}")
    };
    for formula in ["t + 1 = 2", "t <= t", "P(1)", "a = t", "P(a)", "a + 1"] {
        refused(&of(formula), "");
    }
    refused(&of("a < 2 < 3"), "Write each comparison in full");
    refused(&of("a = 01"), "Expected a whole number");
    refused(&of("a^a = 1"), "Expected a whole number");
}

#[test]
fn a_file_with_its_own_int_keeps_it() {
    for src in [
        "sort Int spec s(a: Int) { a = a } proof s { a = a by refl\ndone }",
        "data T { Nat, Int } spec s() { Int = Int } proof s { Int = Int by refl\ndone }",
        "data T { Nat, Int, Real } spec s() { Int = Int } proof s { Int = Int by refl\ndone }",
        "predicate Int() spec s() { Int implies Int } proof s { assume Int\ndone }",
        "sort T spec s(Int: T) { Int = Int } proof s { Int = Int by refl\ndone }",
        "spec Int() { false implies false } proof Int { assume false\ndone }",
    ] {
        checks(src);
    }
    refused(
        "sort Int spec s(a: Int) { a = 1 } proof s { done }",
        "Expected a name",
    );
    // A type in a form is no form.
    checks(
        "data T { Pair(one: Int, two: Int) } spec s(a: Int) { a < 1 implies a < 1 } proof s { assume a < 1\ndone }",
    );
}

#[test]
fn a_line_may_begin_with_a_sign() {
    checks(
        "spec s(a: Int) { a = -a and -a = a implies -a = a }
proof s { assume a = -a and -a = a
a = -a by a = -a
-a = a by -a = a
(a = -a) by a = -a
-a = a by -a = a
done }",
    );
}

#[test]
fn depth_and_length_have_limits() {
    let deep = |n: usize| format!("{}a{}", "(".repeat(n), ")".repeat(n));
    checks(&says(&format!("{} = 1", deep(30))));
    refused(&says(&format!("{} = 1", deep(300))), "nesting limit");
    refused(&says(&format!("a = {}a", "-".repeat(600))), "nesting limit");
    refused(
        &says(&format!("a = {}", "9".repeat(4097))),
        "at most 4096 digits",
    );
}

#[test]
fn there_is_no_record_yet() {
    let src = "spec s(a: Int) { a < 1 implies a < 1 } proof s { assume a < 1\ndone }";
    let why = caffeine_view::record_source(src).unwrap_err();
    assert!(why.contains("whole numbers"), "{why}");
}

#[test]
fn a_file_without_numbers_may_use_the_word() {
    checks(
        "predicate numbers() spec s() { numbers implies numbers }
proof s { assume numbers\nnumbers by numbers\ndone }",
    );
    // Lines about a sort of one's own are never calculated.
    refused(
        "sort Int spec s(a: Int, b: Int, c: Int) { a = b and not b = c implies not a = c or b = c }
proof s { assume a = b and not b = c\nnot a = c or b = c by numbers\ndone }",
        "numbers",
    );
}

#[test]
fn a_calculated_line_says_so() {
    let src = "spec s(n: Int) { n >= 5 implies 5*n >= 15 and n = n }
proof s { assume n >= 5
5*n >= 15 by n >= 5
2*n = n + n by numbers
2*n >= 10 by multiplying n >= 5 by 2
n >= 4 by dividing 2*n >= 10 by 2
n^2 >= 0 by squaring n
n = n by refl
done }";
    let at = src.find("done").unwrap();
    let doc: Value = serde_json::from_str(&check_source(src, at)).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    let facts = doc["scope"]["facts"].as_array().unwrap();
    let kind = |fact: &Value| fact["reason_kind"].as_str().unwrap().to_owned();
    let kinds: Vec<_> = facts.iter().map(kind).collect();
    let calculated = kinds.iter().filter(|kind| *kind == "calculation");
    assert_eq!(calculated.count(), 5, "{kinds:?}");
    // The facts that it rests on are its premises.
    let first = facts.iter().find(|fact| kind(fact) == "calculation");
    assert_eq!(first.unwrap()["inputs"][0]["kind"], "premise");
}
