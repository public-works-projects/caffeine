//! `decreases` on whole numbers, in proofs and on the line of a function: a
//! number may fall only from a floor that is known where it is used.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::Value;

const HEAD: &str = "data L { Nil, Cons(item: Int, rest: L) }
predicate P(Int) predicate Q(L, Int)
postulate spec step(n: Int) { P(n - 1) implies P(n) }
postulate spec up(n: Int) { P(n + 1) implies P(n) }
postulate spec zero(n: Int) { n = 0 implies P(n) }
postulate spec ten(n: Int) { n = 10 implies P(n) }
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

fn proof(says: &str, body: &str) -> String {
    format!("spec s(n: Int, m: Int) {{ {says} }}\nproof s {{\n{body}\ndone }}")
}

#[test]
fn down_to_a_floor_and_up_to_a_limit() {
    checks(&proof(
        "n >= 0 implies P(n)",
        "decreases n\nassume n >= 0
if n = 0 { P(n) by zero(n) } else {
n - 1 >= 0 by n >= 0 and not n = 0
P(n - 1) by s(n - 1, m)
P(n) by step(n) }",
    ));
    checks(&proof(
        "n <= 10 implies P(n)",
        "decreases 10 - n\nassume n <= 10
if n = 10 { P(n) by ten(n) } else {
n + 1 <= 10 by n <= 10 and not n = 10
P(n + 1) by s(n + 1, m)
P(n) by up(n) }",
    ));
}

#[test]
fn without_a_floor_or_a_fall_it_is_refused() {
    for (decreases, uses, message) in [
        (
            "n",
            "n - 1, m",
            "needs a lower bound of `n` that is known here",
        ),
        ("n", "n + 1, m", "needs `n + 1 < n`"),
        ("n", "n, m - 1", "needs something smaller"),
        ("n - m", "n - 1, m - 1", "needs something smaller"),
        ("n*n", "n - 1, m", "needs `(n - 1)*(n - 1) < n*n`"),
        ("max(n, m)", "m, n", "needs something smaller"),
        ("multiset(n, m)", "m, n", "needs something smaller"),
    ] {
        let body = format!("decreases {decreases}\nfalse by s({uses})");
        refused(&proof("false", &body), message);
    }
    // A floor that is another input can fall as well.
    refused(
        &proof(
            "n >= m implies false",
            "decreases n\nassume n >= m
n - 1 >= m - 1 by n >= m
false by s(n - 1, m - 1)",
        ),
        "needs a lower bound of `n`",
    );
    // Known in the other branch only.
    refused(
        &proof(
            "P(n)",
            "decreases n\nif n >= 0 { P(n) by n >= 0 } else { P(n - 1) by s(n - 1, m)\nP(n) by step(n) }",
        ),
        "",
    );
}

#[test]
fn levels_and_data_types_together() {
    let of = |uses: &str| {
        format!(
            "postulate spec all(l: L, n: Int) {{ Q(l, n - 1) implies Q(l, n) }}
spec s(l: L, n: Int) {{ n >= 0 implies Q(l, n) }}
proof s {{ decreases l, n\nassume n >= 0\nn - 1 >= 0 implies Q(l, n - 1) by s({uses})
n - 1 >= 0 by n >= 0\ndone }}"
        )
    };
    // The use is right, the line after it is not.
    refused(&of("l, n - 1"), "do not establish n - 1 >= 0");
    refused(&of("l, n + 1"), "needs `n + 1 < n`");
}

#[test]
fn a_function_may_go_back_to_smaller_numbers() {
    let of = |decreases: &str, says: &str| {
        format!(
            "function f(a: Int, b: Int) -> Int decreases {decreases}\ndef spec f(x: Int, y: Int) {{ {says} }}\nspec s(n: Int) {{ n = n + 0 }} proof s {{ n = n + 0 by numbers\ndone }}"
        )
    };
    checks(&of(
        "a",
        "if x >= 1 { f(x, y) = 2*f(x - 1, y) } else { f(x, y) = 1 }",
    ));
    checks(&of(
        "a - b",
        "if y < x { f(x, y) = f(x, y + 1) } else { f(x, y) = 0 }",
    ));
    for (decreases, says, message) in [
        ("a", "f(x, y) = f(x - 1, y)", "needs a lower bound of `x`"),
        (
            "a",
            "if x >= 0 { f(x, y) = f(x + 1, y) } else { f(x, y) = 0 }",
            "needs `x + 1 < x`",
        ),
        (
            "a",
            "if y >= 1 { f(x, y) = f(y, x) } else { f(x, y) = 0 }",
            "needs `y < x`",
        ),
        (
            "a",
            "if x >= 1 { f(x, y) = 0 } else { f(x, y) = f(x - 1, y) }",
            "needs a lower bound of `x`",
        ),
    ] {
        refused(&of(decreases, says), message);
    }
}

#[test]
fn what_gets_smaller_is_settled_first() {
    refused(
        "function g(a: Int) -> Int decreases a
function f(a: Int) -> Int decreases g(a)
def spec g(x: Int) { if x >= 1 { g(x) = f(x - 1) } else { g(x) = 0 } }
def spec f(x: Int) { if g(x) >= 1 { f(x) = f(x - 1) } else { f(x) = g(x - 1) } }",
        "which is itself defined by going back",
    );
}

#[test]
fn decreases_stays_a_name_where_it_is_one() {
    checks(
        "predicate decreases(Int) spec s(n: Int) { decreases(n) implies decreases(n) }
proof s { assume decreases(n)\ndecreases(n) by decreases(n)\ndone }",
    );
}
