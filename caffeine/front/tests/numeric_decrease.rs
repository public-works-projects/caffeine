//! TERM-NUM and TERM-PREFIX. An integer recursive use needs an earlier whole claim.
#![forbid(unsafe_code)]

use caffeine_front::service::{check_source, scope_source};
use serde_json::Value;

const COUNT_UP: &str = include_str!("../../examples/count_up.caf");
const FLOOR: &str = "0 <= limit - i";
const DROP: &str = "limit - (i + 1) < limit - i";
const CLAIM: &str = "close 0 <= limit - i and limit - (i + 1) < limit - i";
const CALL: &str = "use countUp(i + 1, limit)";

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn accepted(source: &str) {
    let result = check(source);
    assert_eq!(result["status"], "checked", "{source}\n{result}");
}

fn open_at_use(source: &str, call: &str) -> Value {
    let start = source.find(call).unwrap();
    let line = source[..start].lines().count();
    let result = check(source);
    assert_eq!(result["status"], "open", "{source}\n{result}");
    assert_eq!(result["error"]["line"], line, "{source}\n{result}");
    let message = result["error"]["message"].as_str().unwrap();
    assert!(message.contains("close "), "{source}\n{result}");
    result
}

#[test]
fn count_up_uses_a_whole_claim_and_keeps_it_through_a_dot() {
    accepted(COUNT_UP);
    let with_dot = COUNT_UP.replace(CLAIM, &format!("{CLAIM}\n        ."));
    accepted(&with_dot);

    let without_call = COUNT_UP
        .replace(CALL, "")
        .replace("    decreases limit - i\n", "");
    let result = check(&without_call);
    assert_eq!(result["status"], "open", "{result}");
}

#[test]
fn a_missing_whole_claim_leaves_the_use_unavailable_and_shows_a_decrease_goal() {
    let source = COUNT_UP.replace(&format!("        {CLAIM}\n"), "");
    open_at_use(&source, CALL);
    let end = source.find(CALL).unwrap() + CALL.len();
    let scope: Value = serde_json::from_str(&scope_source(&source, end)).unwrap();
    assert_eq!(scope["status"], "scope", "{scope}");
    let goals = scope["goals"].as_array().unwrap();
    assert!(
        goals.iter().any(|goal| goal["kind"] == "decrease"),
        "{scope}"
    );
    let facts = scope["facts"].as_array().unwrap();
    assert!(
        facts.iter().all(|fact| fact["use_name"] != "countUp"),
        "{scope}"
    );
}

#[test]
fn whole_claim_matching_allows_reversal_and_commutation() {
    let floor = "limit + (-i) >= 0";
    let drop = "limit + (-i) > -1 + (limit + (-i))";
    let source = COUNT_UP.replace(FLOOR, floor).replace(DROP, drop).replace(
        &format!("close {floor} and {drop}"),
        &format!("close {drop} and {floor}"),
    );
    accepted(&source);
}

#[test]
fn separate_or_later_claims_do_not_license_the_use() {
    let separate = COUNT_UP.replace(CLAIM, &format!("close {FLOOR}\n        close {DROP}"));
    open_at_use(&separate, CALL);
    let later = COUNT_UP.replace(
        &format!("{CLAIM}\n        {CALL}"),
        &format!("{CALL}\n        {CLAIM}"),
    );
    open_at_use(&later, CALL);
}

#[test]
fn another_arms_claim_cannot_license_the_same_call() {
    const SOURCE: &str = "predicate P(Int)
spec result(n: Int) {
    bound: n >= 0
    show true
}
proof result {
    decreases n
    arith smaller: n - 1 < n by norm
    if P(n) {
        close n >= 0 and n - 1 < n
        use result(n - 1)
        close
    } else {
        close n >= 0 and n - 1 < n
        use result(n - 1)
        close
    }
}";
    accepted(SOURCE);
    let missing = SOURCE.replace("} else {\n        close n >= 0 and n - 1 < n", "} else {");
    let result = check(&missing);
    assert_eq!(result["status"], "open", "{result}");
    assert_eq!(result["error"]["case"], "else", "{result}");
    let end = missing.rfind("use result(n - 1)").unwrap();
    assert_eq!(
        result["error"]["line"],
        missing[..end].lines().count(),
        "{result}"
    );
}

#[test]
fn even_a_guard_stating_the_whole_decrease_still_needs_a_close() {
    let guarded = "spec result(n: Int) { true }
proof result {
    decreases n
    if n >= 0 and n - 1 < n {
        close n >= 0 and n - 1 < n
        use result(n - 1)
        close
    } else { close }
}";
    accepted(guarded);
    let missing = guarded.replace("        close n >= 0 and n - 1 < n\n", "");
    open_at_use(&missing, "use result(n - 1)");
}

#[test]
fn zero_can_cross_the_floor_but_strict_descent_below_it_needs_more() {
    let direct = "spec crossing(n: Int) {
    atZero: n = 0
    floor: n >= 0
    show true
}
proof crossing {
    decreases n
    arith smaller: n - 1 < n by norm
    close n >= 0 and n - 1 < n
    use crossing(n - 1)
    close
}";
    accepted(direct);

    let below = direct
        .replace("atZero: n = 0", "below: n < 0")
        .replace("    floor: n >= 0\n", "")
        .replace("close n >= 0 and n - 1 < n", "close n - 1 < n");
    open_at_use(&below, "use crossing(n - 1)");
}

#[test]
fn unbounded_negative_steps_do_not_license_recursion() {
    let source = "spec impossible(n: Int) {
    negative: n < 0
    show false
}
proof impossible {
    decreases n
    arith smaller: n - 1 < n by norm
    arith staysNegative: n - 1 < 0 by lin 1 smaller, 1 negative
    close n - 1 < n
    use impossible(n - 1)
    close
}";
    open_at_use(source, "use impossible(n - 1)");
}

#[test]
fn each_mutual_edge_has_its_own_scalar_decrease() {
    let mutual = "spec upA(n: Int) {
    bound: n >= 0
    show true
}
proof upA {
    decreases n
    arith smaller: n - 1 < n by norm
    close n >= 0 and n - 1 < n
    use upB(n - 1)
    close
}

spec upB(m: Int) {
    bound: m >= 0
    show true
}
proof upB {
    decreases m
    arith smaller: m - 1 < m by norm
    close m >= 0 and m - 1 < m
    use upA(m - 1)
    close
}";
    accepted(mutual);
    for (claim, call) in [
        ("close n >= 0 and n - 1 < n", "use upB(n - 1)"),
        ("close m >= 0 and m - 1 < m", "use upA(m - 1)"),
    ] {
        let missing = mutual.replace(&format!("    {claim}\n"), "");
        open_at_use(&missing, call);
    }
}
