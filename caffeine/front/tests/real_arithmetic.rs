//! R-ARITH-07. Check authored Real certificates through the public API.
#![forbid(unsafe_code)]

use caffeine_front::{
    parser::parse,
    service::{check_source, scope_source},
};
use serde_json::Value;

fn proof(premises: &str, goal: &str, working: &str) -> String {
    format!(
        "spec claim(x: Real, y: Real, n: Int) {{
{premises}
    show {goal}
}}
proof claim {{
{working}
    close
}}"
    )
}

fn certificate(conclusion: &str, justification: &str) -> String {
    format!("    arith result: {conclusion} by {justification}")
}

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn checked(source: &str) {
    let reply = check(source);
    assert_eq!(reply["status"], "checked", "{source}\n{reply}");
}

fn rejected(source: &str) {
    parse(source).expect("control reaches independent replay");
    let reply = check(source);
    assert_eq!(reply["status"], "input-error", "{source}\n{reply}");
}

fn proves(premises: &str, conclusion: &str, justification: &str) {
    checked(&proof(
        premises,
        conclusion,
        &certificate(conclusion, justification),
    ));
}

fn refuses(premises: &str, conclusion: &str, justification: &str) {
    rejected(&proof(
        premises,
        "true",
        &certificate(conclusion, justification),
    ));
}

#[test]
fn norm_uses_exact_literals_and_sorted_products() {
    for statement in [
        "0.1 + 0.2 = 0.3",
        "2/6 = 1/3",
        "-17/6 + 5/6 = -2.0",
        "(x + 1/2) * (y - 1/3) = x*y + 1/2*y - 1/3*x - 1/6",
        "x > x - 1/3",
    ] {
        proves("", statement, "norm");
    }
    for statement in [
        "0.1 + 0.2 = 0.30000000000000000001",
        "x*y = x*x",
        "0.0 > 0.0",
    ] {
        refuses("", statement, "norm");
    }
    let open = check(&proof("", "x*x >= 0.0", ""));
    assert_eq!(open["status"], "open", "{open}");
}

#[test]
fn lin_applies_fractional_weights_and_exact_constant_residuals() {
    let strict = "    hx: x + y >= 1.0\n    hy: x - y > 1.0";
    let weak = strict.replace("> 1.0", ">= 1.0");
    let weights = "lin 1/2 hx, 1/2 hy";
    proves(strict, "x > 1.0", weights);
    proves(&weak, "x >= 1.0", weights);
    proves(&weak, "x > 2/3", weights);
    refuses(&weak, "x > 1.0", weights);
    refuses(strict, "x >= 4/3", weights);
    refuses(strict, "x > 1.0", "lin 1/2 hx, -1/2 hy");
    proves("    equal: x = y", "1/3*y = 1/3*x", "lin -1/3 equal");
}

#[test]
fn cancellation_preserves_strictness_only_for_positive_weights() {
    proves(
        "    ahead: x > y\n    behind: y >= x",
        "false",
        "lin 1 ahead, 1 behind",
    );
    refuses(
        "    ahead: x >= y\n    behind: y >= x",
        "false",
        "lin 1 ahead, 1 behind",
    );
    refuses(
        "    weak: x >= 0.0\n    strict: y > 0.0",
        "x > 0.0",
        "lin 1 weak, 0 strict",
    );
    refuses("    weak: x >= 0.0", "x >= 0.0", "lin 1 weak, 0 missing");
}

#[test]
fn product_and_square_keep_their_exact_sign_conditions() {
    let positive = "    hx: x > 0.0\n    hy: y > 0.0";
    let weak = "    hx: x > 0.0\n    hy: y >= 0.0";
    proves(positive, "x*y > 0.0", "product hx hy");
    proves(weak, "x*y >= 0.0", "product hx hy");
    refuses(weak, "x*y > 0.0", "product hx hy");
    refuses("    hx: x = y", "x*y >= 0.0", "product hx hx");

    proves("", "(x - 1/3)*(x - 1/3) >= 0.0", "square (x - 1/3)");
    refuses("", "x*x > 0.0", "square x");
    refuses("", "x*y >= 0.0", "square x");
}

#[test]
fn scale_uses_equality_and_antisymmetry_needs_opposite_bounds() {
    proves("    same: x = y", "x*(x - y) = 0.0", "scale same x");
    refuses("    order: x >= y", "x*(x - y) >= 0.0", "scale order x");
    proves(
        "    left: x + 1/2 >= y\n    right: y >= x + 1/2",
        "x + 1/2 = y",
        "antisymm left right",
    );
    refuses(
        "    left: x + 1/2 >= y\n    right: y >= x + 1/3",
        "x + 1/2 = y",
        "antisymm left right",
    );
}

#[test]
fn negated_goal_reverses_order_and_exchanges_weak_and_strict() {
    for relation in ["x >= 1/2", "x > 1/2", "not (x <= 1/2)"] {
        checked(&proof(
            &format!("    enough: {relation}"),
            relation,
            &certificate("false", "lin 1 enough, 1 @goal"),
        ));
    }
    rejected(&proof(
        "    weak: x >= 1/2",
        "x > 1/2",
        &certificate("false", "lin 1 weak, 1 @goal"),
    ));
}

#[test]
fn real_replay_refuses_integer_rounding_and_mixed_rules() {
    proves("    h: 2.0*x >= 1.0", "x >= 1/2", "lin 1/2 h");
    refuses("    h: 2.0*x >= 1.0", "x >= 1.0", "round h 2");
    proves("    h: 2*n >= 1", "n >= 1", "round h 2");

    let mixed = "    real: x >= 0.0\n    integer: n >= 0";
    refuses(mixed, "x >= 0.0", "lin 1 real, 0 integer");
    refuses(mixed, "n >= 0", "lin 1 integer, 0 real");
    let mixed_contradiction = format!("{mixed}\n    negative: n < 0");
    refuses(
        &mixed_contradiction,
        "false",
        "lin 1 integer, 1 negative, 0 real",
    );
    refuses("", "x + 0 = x", "norm");
    refuses("", "x*x >= 0.0", "square n");
}

const PRIVATE: &str = "spec claim(x: Real) {
    h: x >= 0.0
    show true
}
proof claim {
    arith temporary: 0.0 = 0.0 by lin 0 @goal
    arith copied: 0.0 = 0.0 by lin 0 temporary
    close x >= 0.0
    arith after: x >= 0.0 by lin 1 h
    close
}";

fn facts_at(source: &str, needle: &str) -> Vec<Value> {
    let offset = source.find(needle).unwrap();
    let scope: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(scope["status"], "scope", "{scope}");
    scope["facts"].as_array().unwrap().clone()
}

#[test]
fn zero_weight_goal_references_remain_private_transitively() {
    checked(PRIVATE);
    let before = facts_at(PRIVATE, "close x");
    let after = facts_at(PRIVATE, "arith after");
    for label in ["temporary", "copied"] {
        let row = before.iter().find(|row| row["label"] == label).unwrap();
        assert_eq!(row["local_to_goal"], true);
        assert!(after.iter().all(|row| row["label"] != label));
        let leaked = PRIVATE.replace(
            "x >= 0.0 by lin 1 h",
            &format!("0.0 = 0.0 by lin 0 {label}"),
        );
        rejected(&leaked);
    }
}

#[test]
fn exact_fraction_syntax_rejects_a_zero_denominator() {
    for source in [
        proof("", "0/0 = 0.0", ""),
        proof(
            "    h: x >= 0.0",
            "x >= 0.0",
            &certificate("x >= 0.0", "lin 1/0 h"),
        ),
    ] {
        assert!(parse(&source).is_err(), "{source}");
        let reply = check(&source);
        assert_eq!(reply["status"], "input-error", "{source}\n{reply}");
    }
}
