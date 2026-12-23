//! R-ARITH-06c. Discover totalized division laws and recheck the source edits.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::Value;

const CONVENTIONS: [(&str, &str, &str); 3] = [
    ("euclid", "divEuclid", "remEuclid"),
    ("trunc", "divTrunc", "remTrunc"),
    ("floor", "divFloor", "modFloor"),
];

fn claim(premises: &str, target: &str) -> String {
    format!(
        "spec quotient(n: Int, d: Int, e: Int) {{
{premises}
    show {target}
}}
proof quotient {{ close }}"
    )
}

fn suggest(source: &str, answer: &str) -> Value {
    let reply = suggest_source(source, |_| {
        Ok(Observation {
            output: format!("{answer}\n"),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    serde_json::from_str(&reply).unwrap()
}

fn checked(source: &str, expected: &[&str]) -> String {
    let reply = suggest(source, "unknown");
    let edit = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{source}\n{reply}"));
    for rule in expected {
        assert!(
            edit.lines().any(|line| line.trim_end().ends_with(rule)),
            "{rule}\n{edit}"
        );
    }
    assert_eq!(reply["cases"][0]["arithmetic_origin"]["kind"], "source");
    let result: Value = serde_json::from_str(&check_source(edit)).unwrap();
    assert_eq!(result["status"], "checked", "{edit}\n{result}");
    edit.into()
}

#[test]
fn all_conventions_propose_the_literal_zero_pair() {
    for (rule, q, r) in CONVENTIONS {
        let target = format!("{q}(-17, 0) = 0 and {r}(-17, 0) = -17");
        checked(
            &claim("", &target),
            &[
                &format!("by {rule} zero_quotient(-17, 0)"),
                &format!("by {rule} zero_remainder(-17, 0)"),
            ],
        );
        checked(
            &claim("", &format!("{r}(n, 0) = n")),
            &[&format!("by {rule} zero_remainder(n, 0)")],
        );
    }
}

#[test]
fn exact_checked_zero_equality_can_be_oriented_either_way() {
    for (rule, q, r) in CONVENTIONS {
        for known in ["    z: d = 0", "    z: 0 = d"] {
            let target = format!("{q}(n, d) = 0 and {r}(n, d) = n");
            checked(
                &claim(known, &target),
                &[
                    &format!("by {rule} zero_quotient(n, d) from z"),
                    &format!("by {rule} zero_remainder(n, d) from z"),
                ],
            );
        }
    }
    let source = claim("    z: 0 = d + 1", "remTrunc(n, d + 1) = n");
    let edit = checked(&source, &[" from z"]);
    assert!(edit.contains("by trunc zero_remainder"), "{edit}");
}

#[test]
fn whole_use_slots_can_supply_divisor_equalities() {
    let source = "constant divisor: Int
spec zero { divisor = 0 }
postulate zero
spec quotient(n: Int) { modFloor(n, divisor) = n }
proof quotient {
    use zero
    close
}";
    let edit = checked(source, &["by floor zero_remainder(n, divisor) from @1"]);
    let without = edit.replace("    use zero\n", "");
    let result: Value = serde_json::from_str(&check_source(&without)).unwrap();
    assert_eq!(result["status"], "input-error", "{without}\n{result}");
}

#[test]
fn identity_needs_no_guard_at_an_unknown_divisor() {
    for (rule, q, r) in CONVENTIONS {
        let target = format!("{q}(n, d) * d + {r}(n, d) = n");
        for premises in ["", "    z: 0 = d", "    pos: 0 < d"] {
            checked(
                &claim(premises, &target),
                &[&format!("by {rule} identity(n, d)")],
            );
        }
    }
}

#[test]
fn no_zero_guesses_or_unguarded_bounds_even_with_unsat_verdict() {
    for source in [
        claim("", "remTrunc(n, d) = n"),
        claim("    wrong: e = 0", "divFloor(n, d) = 0"),
        claim("    weak: 0 <= d", "divEuclid(n, d) = 0"),
        claim("    both: d = 0 and n = n", "remEuclid(n, d) = n"),
        claim("", "divEuclid(-17, 0) = 1"),
        claim("", "remTrunc(-17, 0) = 17"),
        claim("", "remEuclid(n, 0) >= 0"),
        claim("    z: d = 0", "modFloor(n, d) < d"),
    ] {
        let reply = suggest(&source, "unsat");
        assert_eq!(reply["status"], "open", "{source}\n{reply}");
        assert!(reply["proposal"].is_null(), "{source}\n{reply}");
        assert!(reply["cases"][0]["arithmetic_origin"].is_null());
    }
}
