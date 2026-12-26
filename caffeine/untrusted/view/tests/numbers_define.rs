//! `def spec` with whole numbers: whether its lines agree and leave nothing
//! out is calculated, and so is a condition of written numbers when it is cited.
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

fn two(one: &str, other: &str) -> String {
    format!(
        "function f(a: Int, b: Int) -> Int
def spec one(a: Int, b: Int) {{ {one} }}
def spec two(a: Int, b: Int) {{ {other} }}
spec s(n: Int) {{ n = n + 0 }} proof s {{ n = n + 0 by numbers\ndone }}"
    )
}

#[test]
fn lines_that_never_meet_or_meet_in_one_answer() {
    for (one, other) in [
        ("a <= 0 implies f(a, b) = 1", "a >= 1 implies f(a, b) = 2"),
        ("a < b implies f(a, b) = 1", "b <= a implies f(a, b) = 2"),
        (
            "2*a = 4*b implies f(a, b) = 1",
            "2*a = 4*b + 1 implies f(a, b) = 2",
        ),
        ("a <= 0 implies f(a, b) = -a", "a >= 0 implies f(a, b) = a"),
        ("f(0, b) = b", "a = 0 implies f(a, b) = a + b"),
        ("f(-1, b) = b", "f(0, b) = b + 1"),
        (
            "a < 0 or a > 9 implies f(a, b) = 1",
            "a >= 0 and a <= 9 implies f(a, b) = 2",
        ),
    ] {
        checks(&two(one, other));
    }
}

#[test]
fn lines_that_may_differ_are_refused() {
    for (one, other) in [
        ("a <= 1 implies f(a, b) = 1", "a >= 1 implies f(a, b) = 2"),
        ("a <= b implies f(a, b) = 1", "b <= a implies f(a, b) = 2"),
        ("a <= 1 implies f(a, b) = -a", "a >= 0 implies f(a, b) = a"),
        ("f(0, b) = b", "a <= 0 implies f(a, b) = a + b + 1"),
        (
            "a < 0 or a > 9 implies f(a, b) = 1",
            "a >= 0 and a <= 10 implies f(a, b) = 2",
        ),
        // True, but not to be seen by adding.
        ("a*a < 0 implies f(a, b) = 1", "f(a, b) = 2"),
    ] {
        refused(&two(one, other), "can both apply to one input");
    }
}

#[test]
fn what_is_left_out_is_named() {
    let gaps = |one: &str, other: &str| {
        let doc = run(&two(one, other));
        !doc["defined"][0]["gaps"].as_array().unwrap().is_empty()
    };
    assert!(!gaps(
        "a <= 0 implies f(a, b) = 1",
        "a >= 1 implies f(a, b) = 2"
    ));
    assert!(gaps(
        "a < 0 implies f(a, b) = 1",
        "a >= 1 implies f(a, b) = 2"
    ));
    assert!(gaps("f(0, b) = 1", "f(1, b) = 2"));
}

#[test]
fn a_condition_of_written_numbers_is_calculated_when_it_is_cited() {
    let of = |says: &str, by: &str| {
        format!(
            "predicate P(Int)
function f(n: Int) -> Int
def spec f(n: Int) {{ if n >= 5 {{ f(n) = 1 }} else if not n = 2 {{ f(n) = 2 }} else {{ f(n) = 3 }} }}
postulate spec r(n: Int, m: Int) {{ n + m >= 5 and P(m) implies P(n) }}
spec s(m: Int) {{ P(7) implies {says} }}
proof s {{ assume P(7)\n{says} by {by}\ndone }}"
        )
    };
    checks(&of("f(5) = 1", "f(5)"));
    checks(&of("f(4) = 2", "f(4)"));
    checks(&of("f(2) = 3", "f(2)"));
    checks(&of("P(-2)", "r(-2, 7)"));
    checks(&of("P(5 - 7)", "r(5 - 7, 7)"));
    refused(&of("f(4) = 1", "f(4)"), "f(4) needs 4 >= 5");
    refused(&of("f(2) = 2", "f(2)"), "f(2) needs not 2 = 2");
    refused(&of("P(-3)", "r(-3, 7)"), "r(-3, 7) needs -3 + 7 >= 5");
    // A term and itself.
    checks(
        "predicate P(Int, Int) function size() -> Int
postulate spec r(n: Int, m: Int) { 0 <= n and m <= size() and n >= n implies P(n, m) }
spec s() { P(0, size()) } proof s { P(0, size()) by r(0, size())\ndone }",
    );
    // A name stands in it, so it is asked for.
    refused(&of("f(m*m + 5) = 1", "f(m*m + 5)"), "needs m*m + 5 >= 5");
}

#[test]
fn a_gap_below_many_steps_is_named() {
    let step = |n: usize| format!("n >= {n} implies f(n) = 1\n");
    for count in [2, 13, 40] {
        for steps in [
            (1..=count).map(step).collect::<String>(),
            (1..=count).rev().map(step).collect(),
        ] {
            let src = format!("function f(n: Int) -> Int def spec f(n: Int) {{ {steps} }}");
            let gaps = &run(&src)["defined"][0]["gaps"];
            assert_eq!(
                *gaps,
                serde_json::json!(["`f(n)` if `not n >= 1`"]),
                "{src}"
            );
        }
    }
}
