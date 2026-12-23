//! R-ARITH-06b. Signed division certificates replay through the public frontend.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::check_source};
use num_bigint::BigInt;
use serde_json::Value;

#[derive(Clone, Copy)]
struct Convention {
    rule: &'static str,
    quotient: &'static str,
    remainder: &'static str,
}

const TRUNC: Convention = Convention {
    rule: "trunc",
    quotient: "divTrunc",
    remainder: "remTrunc",
};
const FLOOR: Convention = Convention {
    rule: "floor",
    quotient: "divFloor",
    remainder: "modFloor",
};

fn proof(premises: &str, goal: &str, working: &str) -> String {
    format!(
        "spec claim(n: Int, d: Int, e: Int) {{\n{premises}\n    show {goal}\n}}
proof claim {{\n{working}\n    close\n}}"
    )
}

#[track_caller]
fn status(source: &str, expected: &str) -> Value {
    let reply: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(reply["status"], expected, "{source}\n{reply}");
    reply
}

#[track_caller]
fn checked(source: &str) {
    let reply = status(source, "checked");
    assert_eq!(reply["postulates"], serde_json::json!([]), "{reply}");
}

#[track_caller]
fn rejected_working(premises: &str, conclusion: &str, rule: &str) {
    let source = proof(
        premises,
        "true",
        &format!("    arith bad: {conclusion} by {rule}"),
    );
    parse(&source).expect("control reaches kernel replay");
    let reply = status(&source, "input-error");
    let message = reply["error"]["message"].as_str().unwrap();
    assert!(message.contains("arith bad:"), "{source}\n{reply}");
}

fn checked_pair(convention: Convention, (n, d): (&str, &str), (q, r): (&str, &str)) {
    let Convention {
        rule,
        quotient,
        remainder,
    } = convention;
    let q_goal = format!("{quotient}({n}, {d}) = {q}");
    let r_goal = format!("{r} = {remainder}({n}, {d})");
    let goal = format!("({q_goal}) and ({r_goal})");
    let working = format!(
        "    arith q: {q_goal} by {rule} quotient({n}, {d}, {q}, {r})
    arith r: {r_goal} by {rule} remainder({n}, {d}, {q}, {r})"
    );
    checked(&proof("", &goal, &working));
}

#[test]
fn signed_literal_pairs_follow_their_convention_in_all_quadrants() {
    for (operands, trunc, floor) in [
        (("17", "5"), ("3", "2"), ("3", "2")),
        (("-17", "5"), ("-3", "-2"), ("-4", "3")),
        (("17", "-5"), ("-3", "2"), ("-4", "-3")),
        (("-17", "-5"), ("3", "-2"), ("3", "-2")),
        (("-15", "-5"), ("3", "0"), ("3", "0")),
        (("0", "-5"), ("0", "0"), ("0", "0")),
        (("-2", "5"), ("0", "-2"), ("-1", "3")),
        (("2", "-5"), ("0", "2"), ("-1", "-3")),
        (("-17", "1"), ("-17", "0"), ("-17", "0")),
        (("-17", "-1"), ("17", "0"), ("17", "0")),
    ] {
        checked_pair(TRUNC, operands, trunc);
        checked_pair(FLOOR, operands, floor);
    }
}

#[test]
fn one_goal_distinguishes_all_three_conventions() {
    let goal = "(divTrunc(-17, 5) = -3) and (divFloor(-17, 5) = -4)
        and (divEuclid(-17, 5) = -4) and (divTrunc(17, -5) = -3)
        and (divFloor(17, -5) = -4) and (divEuclid(17, -5) = -3)";
    let working = "    arith truncNeg: divTrunc(-17, 5) = -3 by trunc quotient(-17, 5, -3, -2)
    arith floorNeg: divFloor(-17, 5) = -4 by floor quotient(-17, 5, -4, 3)
    arith euclidNeg: divEuclid(-17, 5) = -4 by euclid quotient(-17, 5, -4, 3)
    arith truncPos: divTrunc(17, -5) = -3 by trunc quotient(17, -5, -3, 2)
    arith floorPos: divFloor(17, -5) = -4 by floor quotient(17, -5, -4, -3)
    arith euclidPos: divEuclid(17, -5) = -3 by euclid quotient(17, -5, -3, 2)";
    checked(&proof("", goal, working));
}

#[test]
fn wrong_convention_sign_companion_or_operand_is_rejected() {
    for (conclusion, rule) in [
        ("divTrunc(-17, 5) = -4", "trunc quotient(-17, 5, -4, 3)"),
        ("modFloor(17, -5) = 2", "floor remainder(17, -5, -3, 2)"),
        ("divTrunc(-17, 5) = -3", "trunc quotient(-17, 5, -3, 2)"),
        ("modFloor(17, -5) = -3", "floor remainder(17, -5, 4, -3)"),
        ("modFloor(17, -5) = -4", "floor remainder(17, -5, -3, -4)"),
        ("divTrunc(-17, 5) = -4", "floor quotient(-17, 5, -4, 3)"),
        ("modFloor(17, -5) = 2", "trunc remainder(17, -5, -3, 2)"),
        ("divFloor(5, -17) = -4", "floor quotient(-17, 5, -4, 3)"),
        ("remTrunc(-17, 5) = -2", "trunc quotient(-17, 5, -3, -2)"),
    ] {
        rejected_working("", conclusion, rule);
    }
}

#[test]
fn full_width_signed_pairs_replay_and_a_tampered_companion_fails() {
    let power = BigInt::from(1) << 4096usize;
    let n = (BigInt::from(1) - &power).to_string();
    let d = (&power - BigInt::from(2)).to_string();
    let floor_remainder = (&power - BigInt::from(3)).to_string();
    checked_pair(TRUNC, (&n, &d), ("-1", "-1"));
    checked_pair(FLOOR, (&n, &d), ("-2", &floor_remainder));
    rejected_working(
        "",
        &format!("divFloor({n}, {d}) = -2"),
        &format!("floor quotient({n}, {d}, -2, -1)"),
    );
}

#[test]
fn both_symbolic_identities_allow_an_optional_exact_guard() {
    for convention in [TRUNC, FLOOR] {
        let Convention {
            rule,
            quotient,
            remainder,
        } = convention;
        let goal = format!("n = {quotient}(n, d) * d + {remainder}(n, d)");
        let certificate = format!("{rule} identity(n, d)");
        let working = format!("    arith law: {goal} by {certificate} from valid");
        checked(&proof("    valid: not (d = 0)", &goal, &working));
        checked(&proof(
            "",
            &goal,
            &format!("    arith law: {goal} by {certificate}"),
        ));
        let wrong = format!("{certificate} from invalid");
        rejected_working("    invalid: not (e = 0)", &goal, &wrong);
    }
}

#[test]
fn floor_intervals_use_strict_divisor_sign_and_correct_endpoints() {
    for (premise, lower, upper) in [
        ("0 < d", "0 <= modFloor(n, d)", "modFloor(n, d) < d"),
        ("d < 0", "d < modFloor(n, d)", "modFloor(n, d) <= 0"),
    ] {
        let goal = format!("({lower}) and ({upper})");
        let working = format!(
            "    arith lo: {lower} by floor lower(n, d) from sign
    arith hi: {upper} by floor upper(n, d) from sign"
        );
        checked(&proof(&format!("    sign: {premise}"), &goal, &working));
    }
    for (premise, conclusion, selector) in [
        ("d >= 0", "0 <= modFloor(n, d)", "lower"),
        ("not (d = 0)", "modFloor(n, d) < d", "upper"),
        ("e > 0", "modFloor(n, d) < d", "upper"),
        ("d < 0", "0 <= modFloor(n, d)", "lower"),
        ("d < 0", "d <= modFloor(n, d)", "lower"),
        ("d < 0", "modFloor(n, d) < 0", "upper"),
        ("d > 0", "modFloor(n, d) <= d", "upper"),
    ] {
        rejected_working(
            &format!("    sign: {premise}"),
            conclusion,
            &format!("floor {selector}(n, d) from sign"),
        );
    }
}

#[test]
fn floor_interval_sign_must_precede_its_use() {
    let goal = "modFloor(n, d) < d";
    let sign = "    arith sign: d > 0 by lin 1 known";
    let upper = "    arith upper: modFloor(n, d) < d by floor upper(n, d) from sign";
    let earlier = proof("    known: d > 0", goal, &format!("{sign}\n{upper}"));
    checked(&earlier);
    let later = proof("    known: d > 0", goal, &format!("{upper}\n{sign}"));
    parse(&later).expect("control reaches kernel replay");
    let reply = status(&later, "input-error");
    assert!(
        reply["error"]["message"]
            .as_str()
            .unwrap()
            .contains("arith upper:")
    );
}

#[test]
fn trunc_has_no_interval_working() {
    for (conclusion, selector) in [
        ("0 <= remTrunc(n, d)", "lower"),
        ("remTrunc(n, d) < d", "upper"),
    ] {
        let working = format!("    arith bad: {conclusion} by trunc {selector}(n, d) from sign");
        let source = proof("    dividend: n > 0\n    sign: d > 0", "true", &working);
        status(&source, "input-error");
    }
}

#[test]
fn all_pairs_require_exact_companions_at_zero() {
    for convention in [TRUNC, FLOOR, EUCLID] {
        let Convention {
            rule,
            quotient,
            remainder,
        } = convention;
        checked_pair(convention, ("-17", "0"), ("0", "-17"));
        for (head, selector, expected, bad) in [
            (quotient, "quotient", "0", "0, 0"),
            (remainder, "remainder", "-17", "1, -17"),
        ] {
            let goal = format!("{head}(-17, 0) = {expected}");
            status(&proof("", &goal, ""), "open");
            rejected_working("", &goal, &format!("{rule} {selector}(-17, 0, {bad})"));
        }
    }
}

const EUCLID: Convention = Convention {
    rule: "euclid",
    quotient: "divEuclid",
    remainder: "remEuclid",
};

#[test]
fn symbolic_zero_requires_the_same_public_divisor() {
    for Convention {
        rule,
        quotient,
        remainder,
    } in [TRUNC, FLOOR, EUCLID]
    {
        for (head, selector, value) in [
            (quotient, "zero_quotient", "0"),
            (remainder, "zero_remainder", "n"),
        ] {
            let goal = format!("{head}(n, d) = {value}");
            let step = format!("{rule} {selector}(n, d) from z");
            let working = format!("    arith law: {goal} by {step}");
            for premise in ["    z: d = 0", "    z: 0 = d"] {
                checked(&proof(premise, &goal, &working));
            }
            checked(&proof(
                "",
                &goal.replace(", d", ", 0"),
                &working.replace(", d", ", 0").replace(" from z", ""),
            ));
            for premise in ["    z: e = 0", "    z: d > 0", "    z: d = 0 or false"] {
                rejected_working(premise, &goal, &step);
            }
            rejected_working("    z: d = 0", &goal, step.trim_end_matches(" from z"));
            rejected_working("    z: d = 0", &goal, &step.replace("from z", "from @goal"));
            rejected_working("    z: d = 0", &format!("{head}(n, d) = 1"), &step);
        }
    }
}
