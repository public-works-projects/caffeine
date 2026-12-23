//! R-ARITH-08. Mixed split and integrality discovery replay without Z3.
#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::Value;

const MIR: &str = "    h: toReal(n) + x >= 0.5\n    hx: x >= 0.0";
const CUT: &str = "toReal(n) + 2.0 * x >= 1.0";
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
    let flipped = "    h: divReal(1.0, 2.0) <= x + toReal(n)\n    hx: 0.0 <= x";
    checked(&problem(flipped, CUT), WORKING);
    checked(
        &problem(
            "    h: toReal(m) + toReal(n) >= 0.5\n    hx: toReal(m) >= 0.0",
            "toReal(n) + 2.0 * toReal(m) >= 1.0",
        ),
        WORKING,
    );
    let negative = "    h: toReal(n) + x >= -1.3\n    hx: x >= 0.0";
    checked(
        &problem(
            negative,
            "divReal(7.0, 10.0) * toReal(n) + x >= divReal(-7.0, 10.0)",
        ),
        "split(n, -2) left 1 h, divReal(3.0, 10.0) @guard right divReal(7.0, 10.0) @guard, 1 hx",
    );
    checked(
        &problem(negative, "toReal(n) + divReal(10.0, 7.0) * x >= -1.0"),
        "split(n, -2) left divReal(10.0, 7.0) h, divReal(3.0, 7.0) @guard right 1 @guard, divReal(10.0, 7.0) hx",
    );
    checked(
        &problem(&MIR.replace(">=", ">"), &CUT.replace(">=", ">")),
        WORKING,
    );
}

#[test]
fn invalid_or_unsupported_splits_leave_the_goal_open() {
    for source in [
        problem("    h: toReal(n) + x >= 0.5", CUT),
        problem(&MIR.replace("hx: x", "hx: y"), CUT),
        problem(&MIR.replace("x >= 0.0", "x <= 0.0"), CUT),
        problem(MIR, "toReal(m) + 2.0 * x >= 1.0"),
        problem(MIR, "toReal(n) + 2.0 * x >= 2.0"),
        problem(MIR, "toReal(n) + 3.0 * x >= 1.0"),
        problem(MIR, &CUT.replace(">=", ">")),
        problem(&MIR.replace("0.5", "0.0"), CUT),
        problem(
            &MIR.replace("toReal(n)", "toReal(n + 1)"),
            &CUT.replace("toReal(n)", "toReal(n + 1)"),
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
    let source = "spec required(n: Int, x: Real) { toReal(n) + x >= 0.5 }
postulate required
spec example(n: Int, x: Real) {
    hx: x >= 0.0
    show toReal(n) + 2.0 * x >= 1.0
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
        "isInt(toReal(n + 1))",
        "isInt(divReal(-12.0, 3.0))",
        "not isInt(-1.3)",
        "not isInt(divReal(1.0, 3.0))",
    ] {
        checked(&problem("", target), "integral");
    }
    for (premise, target) in [
        ("toReal(n) = x", "isInt(x)"),
        ("x != toReal(floorToInt(x))", "not isInt(x)"),
        ("isInt(x)", "x = toReal(floorToInt(x))"),
        ("not isInt(x)", "x != toReal(floorToInt(x))"),
    ] {
        checked(
            &problem(&format!("    h: {premise}"), target),
            "integral_from h",
        );
    }
    for (premise, target) in [
        ("", "isInt(x)"),
        ("", "isInt(divReal(1.0, 3.0))"),
        ("", "not isInt(-2.0)"),
        ("x != toReal(n)", "not isInt(x)"),
        ("x != toReal(floorToInt(y))", "not isInt(x)"),
        ("x = toReal(n)", "isInt(y)"),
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
