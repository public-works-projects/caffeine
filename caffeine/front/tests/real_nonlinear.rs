//! Independent replay of bounded Real nonlinear source proposals.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::Value;

fn discover(spec: &str, answer: &str) -> Value {
    let source = format!("{spec}\nproof claim {{ close }}");
    let response = suggest_source(&source, |_| {
        Ok(Observation {
            output: format!("{answer}\n"),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    let response: Value = serde_json::from_str(&response).unwrap();
    assert_eq!(response["checked"], false, "{source}\n{response}");
    response
}

fn proposal(spec: &str) -> String {
    let response = discover(spec, "unknown");
    let proof = response["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{spec}\n{response}"));
    assert_eq!(response["cases"][0]["arithmetic_origin"]["kind"], "source");
    let replay: Value = serde_json::from_str(&check_source(proof)).unwrap();
    assert_eq!(replay["checked"], true, "{proof}\n{replay}");
    proof.to_owned()
}

#[test]
fn two_strict_real_factors_give_a_strict_product() {
    let proof = proposal(
        "spec claim(x: Real, y: Real) {\n    hx: x > 0.0\n    hy: y > 0.0\n    show x * y > 0.0\n}",
    );
    assert!(proof.contains("by product hx hy"), "{proof}");
    assert!(proof.contains("x * y > 0.0 by product"), "{proof}");

    let weak = proposal(
        "spec claim(x: Real, y: Real) {\n    hx: x > 0.0\n    hy: y >= 0.0\n    show x * y >= 0.0\n}",
    );
    assert!(weak.contains("x * y >= 0.0 by product"), "{weak}");
}

#[test]
fn two_squares_combine_with_exact_rational_weights() {
    let proof = proposal(
        "spec claim(x: Real, y: Real) {\n    show divReal(1.0, 2.0) * x * x + divReal(1.0, 3.0) * y * y >= 0.0\n}",
    );
    assert!(
        proof.contains("by square (x)") && proof.contains("by square (y)"),
        "{proof}"
    );
    assert!(
        proof.contains("by lin 1 @goal, divReal(1.0, 2.0) working1, divReal(1.0, 3.0) working2"),
        "{proof}"
    );
}

#[test]
fn a_mixed_monomial_suggests_a_checked_binomial_square() {
    let proof = proposal("spec claim(x: Real, y: Real) { show x * x + y * y >= 2.0 * x * y }");
    assert!(proof.contains("by square (x - y)"), "{proof}");
}

#[test]
fn scaling_a_real_equality_finds_an_unsigned_factor_and_a_signed_weight() {
    let proof = proposal(
        "spec claim(x: Real, y: Real, z: Real) {\n    same: x + divReal(1.0, 2.0) = y\n    show divReal(1.0, 2.0) * y * z - divReal(1.0, 4.0) * z = divReal(1.0, 2.0) * x * z\n}",
    );
    assert!(proof.contains("by scale same z"), "{proof}");
    assert!(
        proof.contains("by lin divReal(-1.0, 2.0) working1"),
        "{proof}"
    );
}

#[test]
fn solver_verdict_cannot_supply_missing_sign_or_equality() {
    for spec in [
        "spec claim(x: Real, y: Real) {\n    hx: x > 0.0\n    hy: y >= 0.0\n    show x * y > 0.0\n}",
        "spec claim(x: Real) { show x * x > 0.0 }",
        "spec claim(x: Real, y: Real) {\n    hx: x > 0.0\n    show x * y >= 0.0\n}",
        "spec claim(x: Real, y: Real, z: Real) {\n    ordered: x >= y\n    show x * z = y * z\n}",
        "spec claim(x: Real, y: Real) { show divReal(1.0, 2.0) * x * x + divReal(1.0, 3.0) * y * y >= 1.0 }",
    ] {
        let response = discover(spec, "unsat");
        assert!(response["proposal"].is_null(), "{spec}\n{response}");
    }
}

#[test]
fn negated_strict_square_goal_replays_at_the_correct_polarity() {
    let proof = proposal("spec claim(x: Real) { show not (x * x < 0.0) }");
    assert!(proof.contains("by square (x)"), "{proof}");
    let bad = discover("spec claim(x: Real) { show not (x * x <= 0.0) }", "unsat");
    assert!(bad["proposal"].is_null());
}
