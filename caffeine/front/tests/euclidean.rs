//! R-ARITH-06. Check literal Euclidean working without a solver.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::check_source};
use caffeine_kernel::{check, syntax::DeclKind};
use num_bigint::BigInt;
use serde_json::Value;

fn proof(premises: &str, goal: &str, working: &str) -> String {
    format!(
        "spec claim(n: Int, d: Int) {{\n{premises}\n    show {goal}\n}}
proof claim {{\n{working}\n    close\n}}"
    )
}

fn status(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn checked(source: &str) {
    let result = status(source);
    assert_eq!(result["status"], "checked", "{source}\n{result}");
}

fn rejected(source: &str) -> Value {
    parse(source).expect("control reaches the kernel");
    let result = status(source);
    assert_eq!(result["status"], "input-error", "{source}\n{result}");
    result
}

fn literal(n: &str, d: &str, q: &str, r: &str, selector: &str) -> String {
    let goal = if selector == "quotient" {
        format!("divEuclid({n}, {d}) = {q}")
    } else {
        format!("{r} = remEuclid({n}, {d})")
    };
    let line = format!("    arith value: {goal} by euclid {selector}({n}, {d}, {q}, {r})");
    proof("", &goal, &line)
}

#[test]
fn quotient_and_remainder_use_the_same_signed_pair() {
    for (n, d, q, r) in [
        ("17", "5", "3", "2"),
        ("-17", "5", "-4", "3"),
        ("17", "-5", "-3", "2"),
        ("-17", "-5", "4", "3"),
        ("-15", "-5", "3", "0"),
        ("0", "-5", "0", "0"),
        ("-2", "5", "-1", "3"),
        ("2", "-5", "0", "2"),
        ("-17", "1", "-17", "0"),
        ("-17", "-1", "17", "0"),
        ("-4294967297", "4294967296", "-2", "4294967295"),
        ("18446744073709551617", "-18446744073709551616", "-1", "1"),
    ] {
        checked(&literal(n, d, q, r, "quotient"));
        checked(&literal(n, d, q, r, "remainder"));
    }
}

#[test]
fn symbolic_dividends_prove_the_exact_oriented_relations() {
    for (conclusion, certificate) in [
        (
            "n + 1 = divEuclid(n + 1, -5) * -5 + remEuclid(n + 1, -5)",
            "identity(n + 1, -5)",
        ),
        ("0 <= remEuclid(n, 5)", "lower(n, 5)"),
        ("remEuclid(n, -5) > -1", "lower(n, -5)"),
        ("remEuclid(n, 5) < 5", "upper(n, 5)"),
        ("4 >= remEuclid(n, -5)", "upper(n, -5)"),
    ] {
        let working = format!("    arith law: {conclusion} by euclid {certificate}");
        checked(&proof("", conclusion, &working));
    }
}

#[test]
fn identity_builds_its_own_operators_and_can_feed_later_working() {
    let parts = "divEuclid(n, 3) + divEuclid(n, 3) + divEuclid(n, 3) + remEuclid(n, 3)";
    let goal = format!("n = {parts}");
    let line = format!(
        "    arith parts: {parts} = n by euclid identity(n, 3)\n    arith copy: {goal} by lin 1 parts"
    );
    let source = proof("", &goal, &line);
    checked(&source);
    let mut document = parse(&source).unwrap();
    document.decls.retain(|decl| decl.name != "$int.mul");
    check(&document.decls, Some("claim")).unwrap();
}

#[test]
fn euclidean_calls_keep_user_names_and_multiplication_precedence() {
    checked(&proof(
        "",
        "1 + remEuclid(divEuclid(-17, -5), 3) * 2 = 1 + (remEuclid(divEuclid(-17, -5), 3) * 2)",
        "",
    ));
    let source = format!(
        "function div(Int, Int) -> Int\n{}",
        proof("", "div(n, d) = divEuclid(n, d)", "")
    );
    assert_eq!(status(&source)["status"], "open", "{source}");
    checked(
        "spec claim(div: Int, mod: Int) { remEuclid(div, mod) = remEuclid(div, mod) }\nproof claim { close }",
    );
}

#[test]
fn zero_divisor_terms_are_congruent_and_require_explicit_working() {
    for operator in ["divEuclid", "remEuclid"] {
        checked(&proof(
            "    same: n = d",
            &format!("{operator}(n, 0) = {operator}(d, 0)"),
            "",
        ));
    }
    checked(&proof(
        "",
        "remEuclid(n, 0) - remEuclid(n, 0) = 0",
        "    arith cancelled: remEuclid(n, 0) - remEuclid(n, 0) = 0 by norm",
    ));
    for goal in [
        "divEuclid(n, 0) = 0",
        "remEuclid(n, 0) = n",
        "remEuclid(n, 0) = divEuclid(n, 0)",
        "divEuclid(17, 5) = 3",
    ] {
        assert_eq!(status(&proof("", goal, ""))["status"], "open", "{goal}");
    }
    for (conclusion, certificate) in [
        (
            "n = divEuclid(n, 0) * 0 + remEuclid(n, 0)",
            "identity(n, 0)",
        ),
        ("divEuclid(0, 0) = 0", "quotient(0, 0, 0, 0)"),
        ("remEuclid(0, 0) = 0", "remainder(0, 0, 0, 0)"),
    ] {
        let line = format!("    arith law: {conclusion} by euclid {certificate}");
        checked(&proof("", conclusion, &line));
    }
    for (conclusion, certificate) in [
        ("remEuclid(n, 0) >= 0", "lower(n, 0)"),
        ("remEuclid(n, 0) < 0", "upper(n, 0)"),
    ] {
        let line = format!("    arith bad: {conclusion} by euclid {certificate}");
        rejected(&proof("", "n = n", &line));
    }
}

#[test]
fn invalid_witnesses_or_nonexact_rows_are_rejected() {
    for (conclusion, certificate) in [
        ("divEuclid(-17, 5) = -3", "quotient(-17, 5, -3, -2)"),
        ("divEuclid(-17, -5) = 3", "quotient(-17, -5, 3, -2)"),
        ("divEuclid(17, 5) = 3", "quotient(17, 5, 3, 1)"),
        ("remEuclid(17, 5) = 2", "remainder(17, 5, 2, 2)"),
        ("remEuclid(15, 5) = 5", "remainder(15, 5, 2, 5)"),
        ("divEuclid(17, 5) = 2", "quotient(17, 5, 2, 3)"),
        ("divEuclid(18, 5) = 3", "quotient(17, 5, 3, 2)"),
        ("divEuclid(17, 5) = 4", "quotient(17, 5, 3, 2)"),
        ("divEuclid(4, 3) = 1", "remainder(4, 3, 1, 1)"),
        ("remEuclid(4, 3) = 1", "quotient(4, 3, 1, 1)"),
        ("divEuclid(17, 5) >= 3", "quotient(17, 5, 3, 2)"),
        ("remEuclid(n, -5) < -5", "upper(n, -5)"),
        ("remEuclid(n, -5) <= 5", "upper(n, -5)"),
        ("remEuclid(n, 5) >= -1", "lower(n, 5)"),
        ("remEuclid(n, 7) >= 0", "lower(n, 5)"),
        ("false", "identity(n, 5)"),
    ] {
        let line = format!("    arith bad: {conclusion} by euclid {certificate}");
        let result = rejected(&proof("", "n = n", &line));
        assert!(
            result["error"]["message"]
                .as_str()
                .unwrap()
                .contains("arith bad:")
        );
    }
}

#[test]
fn literal_phase_does_not_infer_values_from_proved_equations() {
    for (conclusion, certificate) in [
        ("remEuclid(n, d) >= 0", "lower(n, d)"),
        ("remEuclid(n, 2 + 3) >= 0", "lower(n, 2 + 3)"),
        ("divEuclid(n, 5) = 3", "quotient(n, 5, 3, 2)"),
        ("remEuclid(15 + 2, 5) = 2", "remainder(15 + 2, 5, 3, 2)"),
        ("remEuclid(n, 5) >= 0", "lower(n = n, 5)"),
    ] {
        let line = format!("    arith bad: {conclusion} by euclid {certificate}");
        rejected(&proof("    a: n = 17\n    b: d = 5", "n = n", &line));
    }
}

#[test]
fn signed_pair_limits_check_both_outputs_without_a_widened_product() {
    // The valid product q*d takes 4097 bits. Each operand and result fits.
    let beyond = BigInt::from(1) << 4096usize;
    let n = (BigInt::from(1) - &beyond).to_string();
    let d = (&beyond - BigInt::from(2)).to_string();
    let r = (&beyond - BigInt::from(3)).to_string();
    checked(&literal(&n, &d, "-2", &r, "quotient"));
    checked(&literal(&n, &d, "-2", &r, "remainder"));
    let wrong = (&beyond - BigInt::from(4)).to_string();
    rejected(&literal(&n, &d, "-2", &wrong, "quotient"));

    let result = status(&literal("0", &beyond.to_string(), "0", "0", "quotient"));
    assert_eq!(result["status"], "open", "{result}");
    assert!(
        result["summary"].as_str().unwrap().contains("budget"),
        "{result}"
    );
    checked(&literal("17", "5", "3", "2", "quotient"));
}

#[test]
fn checked_rows_and_witnesses_stay_at_their_program_points() {
    let future = proof(
        "",
        "n = n",
        "    arith copied: remEuclid(n, 5) >= 0 by lin 1 later\n    arith later: remEuclid(n, 5) >= 0 by euclid lower(n, 5)",
    );
    rejected(&future);

    let sibling = "spec claim(n: Int, flag: Bool) { remEuclid(n, 5) >= 0 }
proof claim {
    if flag {
        arith own: remEuclid(n, 5) >= 0 by euclid lower(n, 5)
        close
    } else {
        arith copy: remEuclid(n, 5) >= 0 by lin 1 own
        close
    }
}";
    rejected(sibling);
    checked(&sibling.replace("lin 1 own", "euclid lower(n, 5)"));

    let witness = "spec choose { exists v: Int. v >= 0 }
postulate choose
spec claim { true }
proof claim {
    arith law: remEuclid(w, 5) >= 0 by euclid lower(w, 5)
    use choose with w
    close
}";
    rejected(witness);
    checked(&witness.replace(
        "    arith law: remEuclid(w, 5) >= 0 by euclid lower(w, 5)\n    use choose with w",
        "    use choose with w\n    arith law: remEuclid(w, 5) >= 0 by euclid lower(w, 5)",
    ));
}

#[test]
fn public_ast_rejects_forged_reserved_operator_ranks() {
    for (operator, selector) in [("div", "quotient"), ("mod", "remainder")] {
        let source = literal("17", "5", "3", "2", selector);
        let document = parse(&source).unwrap();
        check(&document.decls, Some("claim")).unwrap();
        let key = format!("$int.{operator}");
        let index = document
            .decls
            .iter()
            .position(|decl| decl.name == key)
            .unwrap();
        for (inputs, output) in [
            (vec!["Int"], "Int"),
            (vec!["Bool", "Int"], "Int"),
            (vec!["Int", "Int"], "Bool"),
        ] {
            let mut decls = document.decls.clone();
            let bad = &mut decls[index];
            bad.kind = DeclKind::Function(
                inputs.into_iter().map(str::to_owned).collect(),
                output.into(),
            );
            let err = check(&decls, Some("claim")).unwrap_err();
            assert!(err.message.contains("rank"), "{err:?}");
        }
    }
}
