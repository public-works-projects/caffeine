//! R-ARITH-08. Mixed split and integrality discovery replay without Z3.
#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::Value;

const MIR: &str = "    h: real(n) + x >= 0.5\n    hx: x >= 0.0";
const CUT: &str = "real(n) + 2.0 * x >= 1.0";
const WORKING: &str = "split(n, 0) left 2 h, 1 @guard right 1 @guard, 2 hx";

fn problem(premises: &str, target: &str) -> String {
    format!(
        "spec example(n: Int, m: Int, x: Real, y: Real) {{
{premises}
    show {target}
}}
proof example {{ close }}"
    )
}

fn suggest(source: &str) -> Value {
    let result = suggest_source(source, |_| {
        Ok(Observation {
            output: "unknown\n".into(),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    serde_json::from_str(&result).unwrap()
}

fn checked(source: &str, working: &str) {
    let reply = suggest(source);
    let edit = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{source}\n{reply}"));
    assert!(edit.contains(&format!(" by {working}\n")), "{edit}");
    assert_eq!(reply["cases"][0]["arithmetic_origin"]["kind"], "source");
    let result: Value = serde_json::from_str(&check_source(edit)).unwrap();
    assert_eq!(result["status"], "checked", "{edit}\n{result}");
}

fn open(source: &str) {
    let reply = suggest(source);
    assert_eq!(reply["status"], "open", "{source}\n{reply}");
    assert!(reply["proposal"].is_null(), "{source}\n{reply}");
}

#[test]
fn both_split_certificates_replay_with_exact_signed_thresholds() {
    checked(&problem(MIR, CUT), WORKING);
    let flipped = "    h: 1/2 <= x + real(n)\n    hx: 0.0 <= x";
    checked(&problem(flipped, CUT), WORKING);
    checked(
        &problem(
            "    h: real(m) + real(n) >= 0.5\n    hx: real(m) >= 0.0",
            "real(n) + 2.0 * real(m) >= 1.0",
        ),
        WORKING,
    );
    let negative = "    h: real(n) + x >= -1.3\n    hx: x >= 0.0";
    checked(
        &problem(negative, "7/10 * real(n) + x >= -7/10"),
        "split(n, -2) left 1 h, 3/10 @guard right 7/10 @guard, 1 hx",
    );
    checked(
        &problem(negative, "real(n) + 10/7 * x >= -1.0"),
        "split(n, -2) left 10/7 h, 3/7 @guard right 1 @guard, 10/7 hx",
    );
    checked(
        &problem(&MIR.replace(">=", ">"), &CUT.replace(">=", ">")),
        WORKING,
    );
}

#[test]
fn invalid_or_unsupported_splits_leave_the_goal_open() {
    for source in [
        problem("    h: real(n) + x >= 0.5", CUT),
        problem(&MIR.replace("hx: x", "hx: y"), CUT),
        problem(&MIR.replace("x >= 0.0", "x <= 0.0"), CUT),
        problem(MIR, "real(m) + 2.0 * x >= 1.0"),
        problem(MIR, "real(n) + 2.0 * x >= 2.0"),
        problem(MIR, "real(n) + 3.0 * x >= 1.0"),
        problem(MIR, &CUT.replace(">=", ">")),
        problem(&MIR.replace("0.5", "0.0"), CUT),
        problem(
            &MIR.replace("real(n)", "real(n + 1)"),
            &CUT.replace("real(n)", "real(n + 1)"),
        ),
        problem(
            &MIR.replace("x >=", "(x * x) >="),
            &CUT.replace(" * x", " * (x * x)"),
        ),
    ] {
        open(&source);
    }
}

#[test]
fn checked_use_slot_can_supply_a_split_row() {
    let source = "spec required(n: Int, x: Real) { real(n) + x >= 0.5 }
postulate required
spec example(n: Int, x: Real) {
    hx: x >= 0.0
    show real(n) + 2.0 * x >= 1.0
}
proof example {
    use required(n, x)
    close
}";
    checked(
        source,
        "split(n, 0) left 2 @1, 1 @guard right 1 @guard, 2 hx",
    );
    open(&source.replace("use required(n, x)", "allow required"));
}

#[test]
fn integrality_uses_exact_literals_and_the_same_subject() {
    for target in [
        "is_integer(real(n + 1))",
        "is_integer(-12/3)",
        "not is_integer(-1.3)",
        "not is_integer(1/3)",
    ] {
        checked(&problem("", target), "integral");
    }
    for (premise, target) in [
        ("real(n) = x", "is_integer(x)"),
        ("x != real(floor(x))", "not is_integer(x)"),
        ("is_integer(x)", "x = real(floor(x))"),
        ("not is_integer(x)", "x != real(floor(x))"),
    ] {
        checked(
            &problem(&format!("    h: {premise}"), target),
            "integral_from h",
        );
    }
    for (premise, target) in [
        ("", "is_integer(x)"),
        ("", "is_integer(1/3)"),
        ("", "not is_integer(-2.0)"),
        ("x != real(n)", "not is_integer(x)"),
        ("x != real(floor(y))", "not is_integer(x)"),
        ("x = real(n)", "is_integer(y)"),
    ] {
        open(&problem(
            &if premise.is_empty() {
                String::new()
            } else {
                format!("    h: {premise}")
            },
            target,
        ));
    }
}
