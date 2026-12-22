//! Combinations of integer measures with structural levels and nested uses.
#![forbid(unsafe_code)]

use caffeine_front::service::{check_source, scope_source};
use serde_json::Value;

fn check(source: &str, status: &str) {
    let reply: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(reply["status"], status, "{source}\n{reply}");
}

fn required(source: &str, call: &str) -> String {
    let offset = source.find(call).unwrap();
    let scope: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(scope["goals"][0]["kind"], "decrease", "{scope}");
    scope["goals"][0]["text"].as_str().unwrap().to_string()
}

#[test]
fn neither_strict_level_alone_is_required() {
    let source = "spec eitherLevel(x: Int, y: Int, u: Int, v: Int) {
    weak: y <= x
    either: (0 <= x and y < x) or (0 <= u and v < u)
    show true
}
proof eitherLevel {
    decreases x, u
    use eitherLevel(y, y, v, v)
    close
}";
    let call = "use eitherLevel";
    let prove = |claim: &str| source.replace(call, &format!("close {claim}\n    {call}"));
    check(source, "open");
    check(&prove("0 <= x and y < x"), "open");
    check(&prove("0 <= u and v < u"), "open");
    check(&prove("(0 <= x and y < x) or (0 <= u and v < u)"), "open");
    let claim = required(source, call);
    check(&prove(&claim), "checked");
    check(
        &prove("(v < u and 0 <= u and y <= x) or (y < x and 0 <= x)"),
        "checked",
    );
}

#[test]
fn a_checked_decrease_can_license_repeated_calls_in_each_child() {
    let source = "spec repeat(n: Int) {
    bound: 0 <= n
    show true
}
proof repeat {
    decreases n
    arith smaller: n - 1 < n by norm
    close 0 <= n and n - 1 < n
    if n = 0 {
        use repeat(n - 1)
        .
        use repeat(n - 1)
    } else {
        use repeat(n - 1)
    }
    close
}";
    check(source, "checked");
    check(
        &source.replace("    close 0 <= n and n - 1 < n\n", ""),
        "open",
    );
}

#[test]
fn the_caller_measure_uses_the_constructor_pattern() {
    let source = "data Nat = Zero | Succ(Nat)
function height(Nat) -> Int
spec visit(t: Nat) { true }
proof visit {
    decreases height(t)
    match t {
        Zero {}
        Succ(k) {
            use visit(k)
        }
    }
    close
}";
    let d = required(source, "use visit");
    assert!(d.contains("0 <= height(Succ(k))"), "{d}");
    assert!(d.contains("height(k) < height(Succ(k))"), "{d}");
    check(&source.replace("height(t)", "height(k)"), "input-error");
}

#[test]
fn numeric_self_calls_cannot_supply_their_own_decrease() {
    let source = "spec loop(n: Int) { false }
proof loop {
    decreases n
    use loop(n)
    close 0 <= n and n < n
    close
}";
    check(source, "open");
    let d = required(source, "use loop");
    assert!(d.contains("n < n"), "{d}");
}

#[test]
fn earlier_results_can_establish_a_later_decrease_only_in_order() {
    let source = "function f(Int) -> Int
spec bound(n: Int) { f(n) <= n }
proof bound {
    decreases n
    if 0 <= n {
        arith smaller: n - 1 < n by norm
        close 0 <= n and n - 1 < n
        use bound(n - 1)
        arith next: f(n - 1) < n by lin 1 @1
        close 0 <= n and f(n - 1) < n
        use bound(f(n - 1))
    }
    close
}";
    // The outer result is intentionally unproved. This test checks the
    // actual recursive steps at a point after both calls.
    let calls = |source: &str| {
        let at = source.find("    }").unwrap();
        let scope: Value = serde_json::from_str(&scope_source(source, at)).unwrap();
        scope["facts"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|v| v["use_name"] == "bound")
            .count()
    };
    assert_eq!(calls(source), 2);
    assert_eq!(calls(&source.replace("        use bound(n - 1)\n", "")), 0);
    assert_eq!(
        calls(&source.replace("        close 0 <= n and f(n - 1) < n\n", "")),
        1
    );
    check(source, "open");
}

#[test]
fn the_copyable_count_up_line_replays_without_editing_its_arithmetic() {
    let example = include_str!("../../examples/count_up.caf");
    let line = "close 0 <= limit - i and limit - (i + 1) < limit - i";
    let call = "use countUp(i + 1, limit)";
    let source = example.replace(&format!("        {line}\n"), "");
    let recovery = format!("close {}", required(&source, call));
    assert_eq!(recovery, line);
    check(
        &source.replace(call, &format!("{recovery}\n        {call}")),
        "checked",
    );
}

#[test]
fn the_outer_goals_private_rows_are_invisible_to_the_decrease() {
    let source = "spec private(n: Int) {
    show n < 0
}
proof private {
    decreases n
    arith hidden: 0 <= n by lin 1 @goal
    if n = n {
        arith smaller: n - 1 < n by norm
        close 0 <= n and n - 1 < n
        use private(n - 1)
    }
    close
}";
    let checked: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(checked["status"], "open", "{checked}");
    assert_eq!(checked["error"]["line"], 9, "{checked}");
}
