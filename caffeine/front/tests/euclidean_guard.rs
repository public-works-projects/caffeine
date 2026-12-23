//! R-ARITH-06. Symbolic divisors require an earlier public whole fact.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::check_source};
use serde_json::Value;

const IDENTITY: &str = "n = divEuclid(n, d) * d + remEuclid(n, d)";
const LOWER: &str = "remEuclid(n, d) >= 0";

fn proof(premises: &str, goal: &str, working: &str) -> String {
    format!(
        "spec claim(n: Int, d: Int, e: Int, flag: Bool) {{
{premises}
    show {goal}
}}
proof claim {{
{working}
    close
}}"
    )
}

fn law(goal: &str, rule: &str, reference: &str) -> String {
    format!("    arith law: {goal} by euclid {rule} from {reference}")
}

fn status(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn checked(source: &str) -> Value {
    let result = status(source);
    assert_eq!(result["status"], "checked", "{source}\n{result}");
    result
}

fn rejected_at_law(source: &str) {
    parse(source).expect("control reaches the kernel");
    let result = status(source);
    assert_eq!(result["status"], "input-error", "{source}\n{result}");
    let message = result["error"]["message"].as_str().unwrap();
    assert!(message.contains("arith law:"), "{source}\n{result}");
}

#[test]
fn exact_symmetric_nonzero_and_all_strict_orientations_supply_the_laws() {
    for guard in [
        "not (d = 0)",
        "not (0 = d)",
        "d > 0",
        "0 < d",
        "d < 0",
        "0 > d",
    ] {
        for (goal, rule) in [(IDENTITY, "identity(n, d)"), (LOWER, "lower(n, d)")] {
            checked(&proof(
                &format!("    known: {guard}"),
                goal,
                &law(goal, rule, "known"),
            ));
        }
    }
    for (guard, goal) in [
        ("0 < d", "remEuclid(n, d) < d"),
        ("d > 0", "d > remEuclid(n, d)"),
        ("d < 0", "remEuclid(n, d) < -d"),
        ("0 > d", "-d > remEuclid(n, d)"),
    ] {
        checked(&proof(
            &format!("    known: {guard}"),
            goal,
            &law(goal, "upper(n, d)", "known"),
        ));
    }
}

#[test]
fn sign_must_prove_the_exact_upper_relation() {
    for (guard, conclusion) in [
        ("not (d = 0)", "remEuclid(n, d) < d"),
        ("not (0 = d)", "remEuclid(n, d) < -d"),
        ("d > 0", "remEuclid(n, d) < -d"),
        ("d < 0", "remEuclid(n, d) < d"),
        ("d > 0", "remEuclid(n, d) <= d"),
        ("d < 0", "remEuclid(n, d) <= -d"),
    ] {
        rejected_at_law(&proof(
            &format!("    known: {guard}"),
            "true",
            &law(conclusion, "upper(n, d)", "known"),
        ));
    }
}

#[test]
fn whole_matched_guard_is_required_even_if_another_premise_would_suffice() {
    rejected_at_law(&proof(
        "    known: d > 0",
        "true",
        "    arith law: remEuclid(n, d) >= 0 by euclid lower(n, d)",
    ));
    for guard in [
        "d >= 0",
        "0 >= d",
        "d = 0",
        "not (d > 0)",
        "not (d <= 0)",
        "not (e = 0)",
        "e > 0",
        "d >= 1",
        "d > 1",
        "d > 0 + 0",
        "2 * d > 0",
        "not (d + 0 = 0)",
        "d > 0 and flag",
        "flag implies d > 0",
    ] {
        let premises = format!("    valid: d > 0\n    nominated: {guard}");
        rejected_at_law(&proof(
            &premises,
            "true",
            &law(LOWER, "lower(n, d)", "nominated"),
        ));
    }
}

#[test]
fn a_symbolic_expression_matches_by_typed_term_identity() {
    let target = "remEuclid(n, d + 1) < d + 1";
    let working = law(target, "upper(n, d + 1)", "known");
    let source = proof("    known: 0 < d + 1", target, &working);
    checked(&source);
    rejected_at_law(&source.replace("known: 0 < d + 1", "known: 0 < 1 + d"));
    rejected_at_law(&source.replace("upper(n, d + 1)", "upper(e, d + 1)"));
    rejected_at_law(&source.replace("upper(n, d + 1)", "upper(n, d)"));
}

#[test]
fn only_earlier_public_arithmetic_can_serve_as_the_guard() {
    let exact = "    arith sign: d > 0 by lin 1 assumed";
    let weak = "    arith sign: d >= 0 by lin 1 assumed";
    let line = law(LOWER, "lower(n, d)", "sign");
    let earlier = proof("    assumed: d > 0", LOWER, &format!("{exact}\n{line}"));
    checked(&earlier);
    rejected_at_law(&earlier.replace(exact, weak));
    rejected_at_law(&proof(
        "    assumed: d > 0",
        LOWER,
        &format!("{line}\n{exact}"),
    ));

    for (working, reference) in [
        ("", "@goal"),
        ("    arith localSign: d > 0 by lin 1 @goal\n", "localSign"),
        (
            "    arith localSign: d > 0 by lin 1 @goal\n    arith copy: d > 0 by lin 1 localSign\n",
            "copy",
        ),
    ] {
        let line = law(LOWER, "lower(n, d)", reference);
        rejected_at_law(&proof(
            "    owning: d <= 0",
            "true",
            &format!("{working}{line}\n    close d <= 0"),
        ));
    }
    let expired = law(LOWER, "lower(n, d)", "localSign");
    rejected_at_law(&proof(
        "    owning: d <= 0",
        "true",
        &format!("    arith localSign: d > 0 by lin 1 @goal\n    close d <= 0\n{expired}"),
    ));
}

#[test]
fn a_sibling_arithmetic_label_cannot_guard_a_later_arm() {
    let source = "spec claim(n: Int, d: Int, flag: Bool) {
    known: d > 0
    show remEuclid(n, d) >= 0
}
proof claim {
    if flag {
        arith armSign: d > 0 by lin 1 known
        arith law: remEuclid(n, d) >= 0 by euclid lower(n, d) from armSign
        close
    } else {
        arith law: remEuclid(n, d) >= 0 by euclid lower(n, d) from known
        close
    }
}";
    checked(source);
    rejected_at_law(&source.replace("from known", "from armSign"));
}

#[test]
fn one_numbered_whole_use_can_supply_a_sign() {
    let source = "constant positive: Int
spec signed { positive > 0 }
postulate signed
spec claim(n: Int) { remEuclid(n, positive) < positive }
proof claim {
    use signed
    arith law: remEuclid(n, positive) < positive by euclid upper(n, positive) from @1
    close
}";
    assert_eq!(checked(source)["postulates"], serde_json::json!(["signed"]));
    rejected_at_law(&source.replace("from @1", "from @2"));
    rejected_at_law(&source.replace("    use signed\n", ""));
    rejected_at_law(&source.replace(
        "    use signed\n    arith law: remEuclid(n, positive) < positive by euclid upper(n, positive) from @1",
        "    arith law: remEuclid(n, positive) < positive by euclid upper(n, positive) from @1\n    use signed",
    ));
}

#[test]
fn a_numbered_use_cannot_be_mined_for_part_of_its_result() {
    let source = "constant positive: Int
spec signed { positive > 0 }
postulate signed
spec claim(n: Int) { true }
proof claim {
    use signed
    arith law: remEuclid(n, positive) >= 0 by euclid lower(n, positive) from @1
    close
}";
    checked(source);
    rejected_at_law(&source.replace("positive > 0 }", "positive > 0 and true }"));

    let split = "predicate Q(Int)
spec witness { (forall z: Int. z > 0 implies Q(z)) implies false }
postulate witness
spec claim(n: Int) { true }
proof claim {
    use witness with d
    arith law: remEuclid(n, d) >= 0 by euclid lower(n, d) from @1
    close
}";
    checked(&split.replace(
        "    arith law: remEuclid(n, d) >= 0 by euclid lower(n, d) from @1\n",
        "",
    ));
    rejected_at_law(split);
}

#[test]
fn symbolic_guard_does_not_enable_quotient_or_remainder_evaluation() {
    for (goal, rule) in [
        ("divEuclid(17, d) = 3", "quotient(17, d, 3, 2)"),
        ("remEuclid(17, d) = 2", "remainder(17, d, 3, 2)"),
    ] {
        let source = proof(
            "    value: d = 5\n    sign: d > 0",
            "true",
            &law(goal, rule, "sign"),
        );
        let result = status(&source);
        assert_eq!(result["status"], "input-error", "{source}\n{result}");
    }
}

#[test]
fn public_ast_cannot_rename_an_implicit_guard_or_anonymous_fact() {
    use caffeine_kernel::syntax::{ArithmeticRule, DeclKind, ProofKind, ProofLine};

    for (prefix, reference) in [
        ("", "sign"),
        ("use sign", "@1"),
        ("arith copy: d > 0 by lin 1 sign", "copy"),
    ] {
        let source = format!(
            "spec claim(n: Int, d: Int) {{
    d > 0
    sign: d > 0
    show true
}}
proof claim {{
    if d > 0 {{
        {prefix}
        arith law: remEuclid(n, d) >= 0 by euclid lower(n, d) from {reference}
    }}
    close
}}"
        );
        checked(&source);
        for hidden in ["$guard.0", "$fact.0"] {
            let mut doc = parse(&source).unwrap();
            let DeclKind::Theorem { proof, .. } = &mut doc.decls.last_mut().unwrap().kind else {
                unreachable!()
            };
            let ProofKind::Guarded { arms, .. } = &mut proof.kind else {
                unreachable!()
            };
            let ProofKind::Close { lines, .. } = &mut arms[0].proof.kind else {
                unreachable!()
            };
            let name = match &mut lines[0] {
                ProofLine::Use(item) => &mut item.name,
                ProofLine::Arithmetic(step) => match &mut step.rule {
                    ArithmeticRule::Division(e) => e.guard.as_mut().unwrap(),
                    ArithmeticRule::Lin(pairs) => &mut pairs[0].1,
                    _ => unreachable!(),
                },
                _ => unreachable!(),
            };
            assert_eq!(name, "sign");
            *name = hidden.into();
            let error = caffeine_kernel::check(&doc.decls, Some("claim")).unwrap_err();
            assert!(
                error.message.contains("named public fact")
                    || error.message.contains("internal fact"),
                "{error:?}"
            );
        }
    }
}
