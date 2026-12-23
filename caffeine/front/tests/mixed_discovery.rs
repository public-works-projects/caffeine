//! R-ARITH-08. Source candidates are checked by replay before publication.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::Value;

fn problem(premises: &str, conclusion: &str) -> String {
    format!(
        "spec example(n: Int, m: Int, x: Real, y: Real) {{
{premises}
    show {conclusion}
}}
proof example {{ close }}"
    )
}

fn suggest(source: &str) -> Value {
    let reply = suggest_source(source, |_| {
        Ok(Observation {
            output: "unknown\n".into(),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    serde_json::from_str(&reply).unwrap()
}

fn checked_proposal(source: &str, expected: &str) -> String {
    let result = suggest(source);
    let edit = result["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{source}\n{result}"));
    assert!(edit.contains(expected), "{edit}");
    assert_eq!(
        result["cases"][0]["arithmetic_origin"]["kind"], "source",
        "{result}"
    );
    let checked: Value = serde_json::from_str(&check_source(edit)).unwrap();
    assert_eq!(checked["status"], "checked", "{edit}\n{checked}");
    edit.into()
}

#[test]
fn direct_scalar_steps_replay_with_no_solver_evidence() {
    for (premises, conclusion, rule) in [
        (
            "    working1: n < m",
            "toReal(m) > toReal(n)",
            "cast working1",
        ),
        ("    h: toReal(n) >= toReal(m + 1)", "m + 1 <= n", "cast h"),
        ("    h: toReal(n) > -1.3", "n >= -1", "tighten h"),
        ("    h: -2.0 > toReal(n)", "n <= -3", "tighten h"),
        ("    h: not (toReal(n) <= -2.0)", "n >= -1", "tighten h"),
        ("", "toReal(floorToInt(x)) <= x", "floor_bounds"),
        ("", "not (x >= toReal(floorToInt(x) + 1))", "floor_bounds"),
        (
            "    first: x < toReal(n + 1)\n    second: x >= toReal(n)",
            "n = floorToInt(x)",
            "floor_unique second first",
        ),
        (
            "    lo: toReal(floorToInt(x)) <= y\n    hi: y < toReal(floorToInt(x) + 1)",
            "floorToInt(x) = floorToInt(y)",
            "floor_unique lo hi",
        ),
        ("", "floorToInt(divReal(-17.0, 5.0)) = -4", "norm"),
        ("", "toReal(n + 1) = toReal(n) + 1.0", "norm"),
    ] {
        let edit = checked_proposal(&problem(premises, conclusion), &format!("by {rule}"));
        if rule == "cast working1" {
            assert!(edit.contains("arith working2:"), "{edit}");
        }
    }
}

#[test]
fn a_whole_earlier_use_has_its_written_slot_number() {
    let source = "spec threshold(n: Int) { toReal(n) > -1.3 }
postulate threshold
spec example(n: Int) { n >= -1 }
proof example {
    use threshold(n)
    close
}";
    checked_proposal(source, "by tighten @1");
    let source = source.replace("use threshold(n)", "allow threshold");
    assert!(suggest(&source)["proposal"].is_null());
}

#[test]
fn mismatched_operands_and_endpoints_cannot_authorize_edits() {
    for (premises, conclusion) in [
        ("    h: n <= m", "toReal(n) < toReal(m)"),
        ("    h: toReal(n) > -1.3", "n >= 0"),
        ("    h: toReal(n) > -1.3", "m >= -1"),
        ("    h: toReal(n) > x", "n >= -1"),
        ("    h: x > -1.3", "n >= -1"),
        ("", "toReal(floorToInt(x)) < x"),
        ("", "x < toReal(floorToInt(y) + 1)"),
        (
            "    lo: toReal(n) <= x\n    hi: x <= toReal(n + 1)",
            "floorToInt(x) = n",
        ),
        (
            "    lo: toReal(n) <= x\n    hi: y < toReal(n + 1)",
            "floorToInt(x) = n",
        ),
        (
            "    lo: toReal(n) <= x\n    hi: x < toReal(m + 1)",
            "floorToInt(x) = n",
        ),
        ("", "floorToInt(x + y) = floorToInt(x) + floorToInt(y)"),
    ] {
        let source = problem(premises, conclusion);
        let reply = suggest(&source);
        assert_eq!(reply["checked"], false, "{source}\n{reply}");
        assert!(reply["proposal"].is_null(), "{source}\n{reply}");
    }
}
