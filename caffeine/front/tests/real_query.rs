#![forbid(unsafe_code)]

use caffeine_front::session::run_with_solver;
use serde_json::{Value, json};

fn inspect(source: &str) -> Result<Value, String> {
    let result = run_with_solver(source, false, |_| {
        panic!("Offline Real query inspection reached the worker")
    })?;
    Ok(result["cases"][0].clone())
}

const EXACT: &str = "data Box = Wrap(Real)
predicate Seen(Box)
spec report(x: Real, n: Int) {
    Seen(Wrap(x))
    n >= -2
    x >= -2.0
    x > divReal(-1.0, 3.0)
    x <= divReal(1.0, 3.0)
    show x * 2.0 + 0.0 < divReal(2.0, 3.0)
}
proof report { close }
";

#[test]
fn native_real_ranks_and_exact_literals_keep_source_sorts() {
    let page = inspect(EXACT).unwrap();
    let smt = page["smt"].as_str().unwrap();
    for line in [
        "(declare-datatypes ((Box 0)) (((Wrap (|$caffeine.field.Wrap.0| Real)))))",
        "(declare-const x Real)",
        "(declare-const n Int)",
        "(assert (>= n -2))",
        "(assert (>= x -2.0))",
        "(assert (> x (/ -1.0 3.0)))",
        "(assert (<= x (/ 1.0 3.0)))",
        "(assert (not (< (+ (* x 2.0) 0.0) (/ 2.0 3.0))))",
    ] {
        assert!(smt.lines().any(|actual| actual == line), "{line}\n{smt}");
    }
    assert!(!smt.contains("declare-sort Real"));
    for internal in ["$int.", "$real.", "$scalar.", "to_real"] {
        assert!(!smt.contains(internal), "{smt}");
    }
    assert_eq!(
        page["declaration_origins"],
        json!([
            "Datatype of sort Box",
            "Signature of Seen",
            "Local x of sort Real",
            "Local n of sort Int"
        ])
    );
    let display = page["query"].as_str().unwrap();
    assert!(display.contains("(x > divReal(-1.0, 3.0))"), "{display}");
    assert!(display.contains("(x >= -2.0)"), "{display}");
    assert!(!display.contains("sort Real"));
}

const TRIGGER: &str = "predicate P(Real)
spec offered(x: Real) {
    P(-(x + divReal(1.0, 3.0)))
    trigger P(-(x + divReal(1.0, 3.0)))
}
postulate offered
spec demo(a: Real) { P(a) }
proof demo {
    allow offered
    close
}
";

#[test]
fn source_trigger_operators_are_typed_before_native_encoding() {
    let page = inspect(TRIGGER).unwrap();
    let smt = page["smt"].as_str().unwrap();
    let term = "(P (* -1.0 (+ x (/ 1.0 3.0))))";
    assert!(
        smt.contains(&format!("(! {term} :pattern ({term})")),
        "{smt}"
    );
    assert!(!smt.contains("$scalar."));

    let mixed = TRIGGER.replace("trigger P(-(x + divReal(1.0, 3.0)))", "trigger P(-(x + 1))");
    let page = inspect(&mixed).unwrap();
    assert_eq!(page["smt"], "");
    assert!(
        page["warnings"][0]
            .as_str()
            .unwrap()
            .contains("same scalar sort")
    );
}

#[test]
fn a_mixed_sort_formula_never_reaches_the_query() {
    let mixed = EXACT.replace("x * 2.0", "x * n");
    let error = inspect(&mixed).unwrap_err();
    assert!(error.contains("sort") || error.contains("Int"), "{error}");
}

#[test]
fn a_result_ascription_can_select_real_without_changing_its_identity() {
    let source = "constant seed[A]: A
predicate Seen(Real)
spec choose() { Seen(seed[Real] + divReal(2.0, 6.0)) }
proof choose { close }
";
    let page = inspect(source).unwrap();
    let smt = page["smt"].as_str().unwrap();
    assert!(
        smt.contains("(assert (not (Seen (+ (as seed Real) (/ 2.0 6.0)))))"),
        "{smt}"
    );
    let display = page["query"].as_str().unwrap();
    assert!(
        display.contains("Seen((seed[Real] + divReal(2.0, 6.0)))"),
        "{display}"
    );
    assert_eq!(inspect(display).unwrap()["smt"], smt);
}

#[test]
fn real_literals_share_a_reopenable_query_with_signed_division() {
    let source = "function height(Int) -> Real
spec target(x: Real, n: Int, d: Int) {
    show x * divReal(-1.0, 3.0) = height(divFloor(n, d))
}
proof target { close }
";
    let page = inspect(source).unwrap();
    let smt = page["smt"].as_str().unwrap();
    assert!(smt.contains("(* x (/ -1.0 3.0))"), "{smt}");
    assert!(smt.contains("(height (ite (= d 0) 0 (ite (> d 0)"), "{smt}");
    let reopened = inspect(page["query"].as_str().unwrap()).unwrap();
    assert_eq!(
        reopened["smt"]
            .as_str()
            .unwrap()
            .lines()
            .find(|l| l.starts_with("(assert ")),
        smt.lines().find(|l| l.starts_with("(assert ")),
    );
    let warnings = reopened["warnings"].as_array().unwrap();
    assert_eq!(warnings.len(), 2);
    assert!(warnings[0].as_str().unwrap().contains("native div and mod"));
}

#[test]
fn real_trigger_typing_preserves_rejection_of_nested_signed_division() {
    let source = "predicate P(Real)
function height(Int) -> Real
spec offered(n: Int, d: Int) {
    P(height(divFloor(n, d)) + divReal(1.0, 3.0))
    trigger P(height(divFloor(n, d)) + divReal(1.0, 3.0))
}
postulate offered
spec target(x: Real) {
    premise: P(x)
    show P(x)
}
proof target {
    allow offered
    close
}
";
    let page = inspect(source).unwrap();
    assert_eq!(page["checked"], true);
    assert_eq!(page["smt"], "");
    let warning = page["warnings"][0].as_str().unwrap();
    assert!(warning.contains("Trigger contains divFloor"), "{page}");
}

#[test]
fn explicit_quotient_in_a_raw_copy_keeps_its_term_shape() {
    let source = "constant x: Real\nspec {\n    x = divReal(-1.0, 3.0)\n    show false\n}\n";
    let page = inspect(source).unwrap();
    let warnings = page["warnings"].as_array().unwrap();
    assert!(
        !warnings
            .iter()
            .any(|msg| msg.as_str().unwrap().contains("changes the Parsed"))
    );
    assert!(page["smt"].as_str().unwrap().contains("(/ -1.0 3.0)"));
}

#[test]
fn real_zero_completion_is_explicit_and_copies_preserve_the_native_division() {
    let source = "spec zero(x: Real, d: Real) {
    show divReal(x, d) = divReal(x, 0.0)
}
proof zero { close }";
    let page = inspect(source).unwrap();
    let smt = page["smt"].as_str().unwrap();
    assert!(smt.contains("(= (ite (= d 0.0) 0.0 (/ x d)) 0.0)"), "{smt}");
    let copy = inspect(page["query"].as_str().unwrap()).unwrap();
    let line = |p: &Value| {
        p["smt"]
            .as_str()
            .unwrap()
            .lines()
            .find(|s| s.starts_with("(assert "))
            .unwrap()
            .to_owned()
    };
    assert_eq!(line(&page), line(&copy));
    assert!(
        copy["warnings"][0]
            .as_str()
            .unwrap()
            .contains("native Z3 Real division")
    );
    assert!(page["warnings"].as_array().unwrap().is_empty());
}
