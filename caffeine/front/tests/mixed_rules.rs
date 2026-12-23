//! R-ARITH-08. Replay mixed scalar certificates without a solver.
#![forbid(unsafe_code)]

use caffeine_front::{
    parser::parse,
    service::{check_source, scope_source},
};
use serde_json::Value;

fn proof(premises: &str, goal: &str, result: &str, rule: &str) -> String {
    format!(
        "spec mixed(n: Int, m: Int, x: Real, y: Real) {{
{premises}
    show {goal}
}}
proof mixed {{
    arith result: {result} by {rule}
    close
}}"
    )
}

fn status(source: &str, expected: &str) {
    let reply: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(reply["status"], expected, "{source}\n{reply}");
}

fn proves(premises: &str, conclusion: &str, rule: &str) {
    status(&proof(premises, conclusion, conclusion, rule), "checked");
}

fn rejected(source: &str) {
    parse(source).expect("control must reach independent replay");
    status(source, "input-error");
}

fn refuses(premises: &str, conclusion: &str, rule: &str) {
    rejected(&proof(premises, "true", conclusion, rule));
}

#[test]
fn cast_preserves_and_reflects_exact_typed_comparisons() {
    for (premise, conclusion) in [
        ("n = m", "toReal(n) = toReal(m)"),
        ("toReal(n + 1) = toReal(m)", "n + 1 = m"),
        ("n <= m", "toReal(m) >= toReal(n)"),
        ("toReal(n) >= toReal(m + 1)", "m + 1 <= n"),
        ("n > m", "toReal(m) < toReal(n)"),
        ("toReal(n) < toReal(m)", "m > n"),
    ] {
        proves(&format!("    h: {premise}"), conclusion, "cast h");
    }

    for (premise, conclusion) in [
        ("n <= m", "toReal(n) < toReal(m)"),
        ("n < m", "toReal(m) < toReal(n)"),
        ("n = m", "toReal(n + 1) = toReal(m)"),
        ("toReal(n) <= x", "n <= m"),
        ("x = y", "n = m"),
    ] {
        refuses(&format!("    h: {premise}"), conclusion, "cast h");
    }
}

#[test]
fn tightening_uses_the_correct_strict_endpoint_and_sign() {
    for (threshold, expected) in [
        ("-1.3", [-1, -1, -2, -2]),
        ("-2.0", [-2, -1, -2, -3]),
        ("0.0", [0, 1, 0, -1]),
        ("divReal(13.0, 10.0)", [2, 2, 1, 1]),
    ] {
        for ((real_order, int_order, stronger), bound) in [
            (">=", ">=", 1),
            (">", ">=", 1),
            ("<=", "<=", -1),
            ("<", "<=", -1),
        ]
        .into_iter()
        .zip(expected)
        {
            let premise = format!("    h: toReal(n) {real_order} {threshold}");
            proves(&premise, &format!("n {int_order} {bound}"), "tighten h");
            refuses(
                &premise,
                &format!("n {int_order} {}", bound + stronger),
                "tighten h",
            );
        }
    }

    for (premise, conclusion) in [
        ("x > -1.3", "n >= -1"),
        ("toReal(n) > -1.3", "m >= -1"),
        ("toReal(n) > x", "n >= -1"),
        ("toReal(n) > -1.3", "n <= -1"),
    ] {
        refuses(&format!("    h: {premise}"), conclusion, "tighten h");
    }
}

#[test]
fn floor_bounds_have_an_exact_lower_and_strict_upper_endpoint() {
    proves("", "toReal(floorToInt(x)) <= x", "floor_bounds");
    proves("", "x < toReal(floorToInt(x) + 1)", "floor_bounds");
    refuses("", "toReal(floorToInt(x)) < x", "floor_bounds");
    refuses("", "toReal(floorToInt(x) + 1) <= x", "floor_bounds");
    refuses("", "x < toReal(floorToInt(y) + 1)", "floor_bounds");
}

#[test]
fn floor_uniqueness_requires_both_bounds_on_the_same_interval() {
    let lower = "    lo: toReal(n) <= x";
    let upper = "    hi: x < toReal(n + 1)";
    let premises = format!("{lower}\n{upper}");
    proves(&premises, "floorToInt(x) = n", "floor_unique lo hi");
    refuses(lower, "floorToInt(x) = n", "floor_unique lo hi");
    refuses(&premises, "floorToInt(x) = n + 1", "floor_unique lo hi");
    for wrong_upper in [
        "    hi: x <= toReal(n + 1)",
        "    hi: y < toReal(n + 1)",
        "    hi: x < toReal(m + 1)",
        "    hi: x < toReal(n + 2)",
    ] {
        refuses(
            &format!("{lower}\n{wrong_upper}"),
            "floorToInt(x) = n",
            "floor_unique lo hi",
        );
    }
}

#[test]
fn norm_uses_euclidean_floor_and_ring_embedding() {
    for conclusion in [
        "floorToInt(toReal(n)) = n",
        "floorToInt(divReal(-17.0, 5.0)) = -4",
        "floorToInt(-2.0) = -2",
        "floorToInt(divReal(17.0, 5.0)) = 3",
        "floorToInt(0.0) = 0",
        "toReal(-4) = -4.0",
        "toReal(n + 1) = toReal(n) + 1.0",
        "toReal((n - m) * n) = (toReal(n) - toReal(m)) * toReal(n)",
        "toReal(-n) + toReal(n) = 0.0",
        "toReal(floorToInt(x) + 1) = toReal(floorToInt(x)) + 1.0",
    ] {
        proves("", conclusion, "norm");
    }
    for conclusion in [
        "floorToInt(divReal(-17.0, 5.0)) = -3",
        "floorToInt(-2.0) = -3",
        "floorToInt(toReal(n)) = m",
        "floorToInt(x + y) = floorToInt(x) + floorToInt(y)",
        "toReal(n) = x",
        "toReal(floorToInt(x)) = toReal(floorToInt(y))",
    ] {
        refuses("", conclusion, "norm");
    }
}

const PRIVATE: &str = "spec mixed(n: Int) {
    enough: toReal(n) >= -1.3
    show true
}
proof mixed {
    arith temporary: n <= -2 by tighten @goal
    arith lifted: toReal(n) <= toReal(-2) by cast temporary
    close toReal(n) >= -1.3
    arith ordinary: n >= -1 by tighten enough
    close
}";

fn facts_at(source: &str, needle: &str) -> Vec<Value> {
    let offset = source.find(needle).unwrap();
    let reply: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(reply["status"], "scope", "{reply}");
    reply["facts"].as_array().unwrap().clone()
}

#[test]
fn mixed_rows_inherit_goal_privacy_and_retire_at_the_checkpoint() {
    status(PRIVATE, "checked");
    let before = facts_at(PRIVATE, "close toReal(n)");
    let after = facts_at(PRIVATE, "arith ordinary");
    for label in ["temporary", "lifted"] {
        let row = before.iter().find(|row| row["label"] == label).unwrap();
        assert_eq!(row["local_to_goal"], true, "{row}");
        assert!(after.iter().all(|row| row["label"] != label));
    }
    rejected(&PRIVATE.replace("n >= -1 by tighten enough", "n <= -2 by cast lifted"));
    status(&PRIVATE.replace("show true", "show false"), "open");
}
