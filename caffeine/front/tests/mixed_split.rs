//! R-ARITH-08. Check the scoped mixed split and integrality rules without Z3.
#![forbid(unsafe_code)]

use caffeine_front::{
    parser::parse,
    service::{check_source, scope_source},
};
use serde_json::Value;

const MIR_PREMISES: &str = "    h: toReal(n) + x >= 0.5\n    hx: x >= 0.0";
const MIR_GOAL: &str = "toReal(n) + 2.0 * x >= 1.0";
const MIR_SPLIT: &str = "split(n, 0) left 2 h, 1 @guard right 1 @guard, 2 hx";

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

fn proves(premises: &str, goal: &str, rule: &str) {
    status(&proof(premises, goal, goal, rule), "checked");
}

fn replay_rejects(source: &str) {
    parse(source).expect("well-formed control must reach replay");
    status(source, "input-error");
}

fn refuses(premises: &str, result: &str, rule: &str) {
    replay_rejects(&proof(premises, "true", result, rule));
}

#[test]
fn split_uses_two_local_guards_at_the_exact_integer_threshold() {
    proves(MIR_PREMISES, MIR_GOAL, MIR_SPLIT);
    for rule in [
        "split(n, 0) left 2 h right 1 @guard, 2 hx",
        "split(n, 0) left 2 h, 1 @guard right 2 hx",
        "split(n, 0) left 1 @guard, 2 hx right 2 h, 1 @guard",
        "split(n, 0) left 2 h, -1 @guard right 1 @guard, 2 hx",
        "split(m, 0) left 2 h, 1 @guard right 1 @guard, 2 hx",
        "split(x, 0) left 2 h, 1 @guard right 1 @guard, 2 hx",
    ] {
        refuses(MIR_PREMISES, MIR_GOAL, rule);
    }
    refuses(MIR_PREMISES, "n >= 0", MIR_SPLIT);

    let premises = "    h: toReal(n) + x >= -1.3\n    hx: x >= 0.0";
    let goal = "divReal(7.0, 10.0) * toReal(n) + x >= divReal(-7.0, 10.0)";
    let split =
        "split(n, -2) left 1 h, divReal(3.0, 10.0) @guard right divReal(7.0, 10.0) @guard, 1 hx";
    proves(premises, goal, split);
    for threshold in ["-3", "-1"] {
        refuses(premises, goal, &split.replace("-2", threshold));
    }
}

#[test]
fn both_arms_must_establish_strictness_or_a_contradiction() {
    let strict = "    h: toReal(n) + x > 0.5\n    hx: x > 0.0";
    let target = "toReal(n) + 2.0 * x > 1.0";
    proves(strict, target, MIR_SPLIT);
    for weak in [
        strict.replace("> 0.5", ">= 0.5"),
        strict.replace("> 0.0", ">= 0.0"),
    ] {
        refuses(&weak, target, MIR_SPLIT);
    }

    let incompatible = "    lo: toReal(n) > 0.0\n    hi: toReal(n) < 1.0";
    let refute = "split(n, 0) left 1 lo, 1 @guard right 1 hi, 1 @guard";
    proves(incompatible, "false", refute);
    for weak in [
        incompatible.replace("> 0.0", ">= 0.0"),
        incompatible.replace("< 1.0", "<= 1.0"),
    ] {
        refuses(&weak, "false", refute);
    }
}

#[test]
fn split_rejects_malformed_arms_and_nonlocal_inputs() {
    for rule in [
        "split(n, 0) left 2 h, 1 @guard",
        "split(n, 0) right 1 @guard, 2 hx",
        "split(n, 0) left 2 h, 1 @guard right",
        "split(n, 0) left 2 h, 1 @guard left 1 @guard, 2 hx",
        "split(n, 0.0) left 2 h, 1 @guard right 1 @guard, 2 hx",
        "split(n + 1, 0) left 2 h, 1 @guard right 1 @guard, 2 hx",
        "split(n, 0) left 2 h, 1 @guard right 1 @left, 2 hx",
    ] {
        status(&proof(MIR_PREMISES, "true", MIR_GOAL, rule), "input-error");
    }
    status(
        &proof(MIR_PREMISES, "true", "toReal(n) <= 0.0", "lin 1 @guard"),
        "input-error",
    );
    refuses(
        MIR_PREMISES,
        MIR_GOAL,
        &MIR_SPLIT.replace("2 h,", "2 result,"),
    );

    let sibling = format!(
        "spec mixed(n: Int, x: Real) {{
{MIR_PREMISES}
    show true
}}
proof mixed {{
    if n = 0 {{
        arith sibling: toReal(n) + x >= 0.5 by lin 1 h
        close
    }} else {{
        arith cut: {MIR_GOAL} by {MIR_SPLIT}
        close
    }}
}}"
    );
    status(&sibling, "checked");
    replay_rejects(&sibling.replace("left 2 h,", "left 2 sibling,"));
}

#[test]
fn integral_uses_embeddings_and_exact_signed_rational_literals() {
    for goal in [
        "isInt(toReal(n + 1))",
        "isInt(divReal(-12.0, 3.0))",
        "isInt(0.0)",
        "not isInt(-1.3)",
        "not isInt(divReal(1.0, 3.0))",
    ] {
        proves("", goal, "integral");
    }
    for result in [
        "isInt(x)",
        "isInt(-1.3)",
        "not isInt(toReal(n))",
        "not isInt(-2.0)",
    ] {
        refuses("", result, "integral");
    }
    refuses("", "isInt(n)", "integral");
}

#[test]
fn integral_from_checks_the_image_equivalences_and_exact_subject() {
    for (premise, goal) in [
        ("x = toReal(n)", "isInt(x)"),
        ("toReal(n) = x", "isInt(x)"),
        ("x = toReal(floorToInt(x))", "isInt(x)"),
        ("isInt(x)", "x = toReal(floorToInt(x))"),
        ("x != toReal(floorToInt(x))", "not isInt(x)"),
        ("not isInt(x)", "x != toReal(floorToInt(x))"),
    ] {
        proves(&format!("    h: {premise}"), goal, "integral_from h");
    }
    for (premise, result) in [
        ("x != toReal(n)", "not isInt(x)"),
        ("x != toReal(floorToInt(y))", "not isInt(x)"),
        ("isInt(x)", "x = toReal(n)"),
        ("not isInt(x)", "y != toReal(floorToInt(y))"),
        ("not isInt(x)", "x = toReal(floorToInt(x))"),
        ("x = toReal(n)", "isInt(y)"),
    ] {
        refuses(&format!("    h: {premise}"), result, "integral_from h");
    }
}

fn facts_at(source: &str, needle: &str) -> Vec<Value> {
    let offset = source.find(needle).unwrap();
    let scope: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(scope["status"], "scope", "{scope}");
    scope["facts"].as_array().unwrap().clone()
}

fn private_until(source: &str, checkpoint: &str, labels: &[&str]) {
    let before = facts_at(source, checkpoint);
    let after = facts_at(source, "arith after");
    for label in labels {
        let row = before.iter().find(|row| row["label"] == *label).unwrap();
        assert_eq!(row["local_to_goal"], true, "{row}");
        assert!(after.iter().all(|row| row["label"] != *label));
    }
}

#[test]
fn either_split_arm_can_taint_the_result_even_at_zero_weight() {
    for arms in [
        "left 2 h, 1 @guard, 0 @goal right 1 @guard, 2 hx",
        "left 2 h, 1 @guard right 1 @guard, 2 hx, 0 @goal",
    ] {
        let source = format!(
            "spec mixed(n: Int, x: Real) {{
{MIR_PREMISES}
    show true
}}
proof mixed {{
    arith temporary: {MIR_GOAL} by split(n, 0) {arms}
    close toReal(n) + x >= 0.5
    arith after: x >= 0.0 by lin 1 hx
    close
}}"
        );
        status(&source, "checked");
        private_until(&source, "close toReal(n)", &["temporary"]);
        replay_rejects(&source.replace("by lin 1 hx", "by lin 0 temporary, 1 hx"));
    }
}

#[test]
fn integral_from_can_use_only_the_current_negated_goal() {
    let source = "spec mixed(x: Real) {
    known: not isInt(x)
    show true
}
proof mixed {
    arith temporary: x = toReal(floorToInt(x)) by integral_from @goal
    arith copied: isInt(x) by integral_from temporary
    close not isInt(x)
    arith after: x != toReal(floorToInt(x)) by integral_from known
    close
}";
    status(source, "checked");
    private_until(source, "close not isInt(x)", &["temporary", "copied"]);
    replay_rejects(&source.replace("by integral_from known", "by integral_from copied"));
    status(&source.replace("show true", "show false"), "open");
}
