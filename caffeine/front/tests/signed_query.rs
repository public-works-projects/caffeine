#![forbid(unsafe_code)]

use caffeine_discovery::snapshot;
use caffeine_front::session::run_with_solver;
use serde_json::Value;

fn inspect(source: &str) -> Value {
    run_with_solver(source, false, |_| {
        panic!("Offline signed division inspection reached the worker")
    })
    .unwrap()
}

fn assertions(script: &str) -> Vec<&str> {
    script
        .lines()
        .filter(|line| line.starts_with("(assert "))
        .collect()
}

const CONVENTIONS: &str = "spec conventions(n: Int, d: Int) {
    show divTrunc(n, d) = remTrunc(n, d) and divFloor(n, d) = modFloor(n, d)
}
proof conventions { close }
";

#[test]
fn signed_operations_export_with_zero_guard_before_sign_transforms() {
    let report = inspect(CONVENTIONS);
    let page = &report["cases"][0];
    let smt = page["smt"].as_str().unwrap();
    for expansion in [
        "(ite (= d 0) (div n d) (ite (>= n 0) (div n d) (* -1 (div (* -1 n) d))))",
        "(ite (= d 0) (mod n d) (ite (>= n 0) (mod n d) (* -1 (mod (* -1 n) d))))",
        "(ite (= d 0) (div n d) (ite (> d 0) (div n d) (div (* -1 n) (* -1 d))))",
        "(ite (= d 0) (mod n d) (ite (> d 0) (mod n d) (* -1 (mod (* -1 n) (* -1 d)))))",
    ] {
        assert!(smt.contains(expansion), "{expansion}\n{smt}");
    }
    assert!(!smt.contains("$int."));
    assert!(!smt.contains("(- "));

    let display = page["query"].as_str().unwrap();
    assert!(display.contains("if (d = 0) then divEuclid(n, d)"));
    assert!(display.contains("if (d > 0) then remEuclid(n, d)"));
    assert_eq!(
        assertions(&snapshot::reopen(display).unwrap()),
        assertions(smt)
    );
}

#[test]
fn nested_signed_operations_reopen_with_the_same_native_structure() {
    let source = "spec nested(a: Int, b: Int) {
    show divFloor(remTrunc(a, b), remEuclid(a, b)) = 3
}
proof nested { close }
";
    let report = inspect(source);
    let page = &report["cases"][0];
    let display = page["query"].as_str().unwrap();
    let smt = page["smt"].as_str().unwrap();
    let reopened = snapshot::reopen(display).unwrap();
    assert_eq!(assertions(&reopened), assertions(smt));
    assert!(smt.contains("(ite (= (mod a b) 0)"), "{smt}");
    assert!(smt.contains("(div (ite (= b 0) (mod a b)"), "{smt}");
}

#[test]
fn schematic_display_reopens_the_expansion_as_checked_source() {
    let source = "constant seed[A]: A
spec choose(d: Int) { divFloor(seed[Int], d) = 0 }
proof choose { close }
";
    let report = inspect(source);
    let original = &report["cases"][0];
    let display = original["query"].as_str().unwrap();
    assert!(display.contains("divEuclid(seed[Int], d)"), "{display}");
    let reopened = inspect(display);
    let original_smt = original["smt"]
        .as_str()
        .unwrap()
        .replace("(declare-const d Int)", "(declare-fun d () Int)");
    assert_eq!(reopened["cases"][0]["smt"], original_smt);
}

#[test]
fn signed_operations_nested_in_triggers_block_discovery_and_leave_replay_intact() {
    let source = "predicate P(Int)
spec offered(x: Int, d: Int) {
    P(divTrunc(x, d))
    trigger P(divTrunc(x, d))
}
postulate offered
spec target(a: Int) {
    premise: P(a)
    show P(a)
}
proof target {
    allow offered
    close
}
";
    let report = inspect(source);
    assert_eq!(report["checked"], true, "{report}");
    let page = &report["cases"][0];
    assert_eq!(page["smt"], "");
    let message = page["warnings"][0].as_str().unwrap();
    assert!(message.contains("Trigger contains divTrunc"), "{report}");
    assert!(message.contains("unsupported in Z3 patterns"), "{report}");
}

#[test]
fn deeply_nested_signed_calls_exhaust_the_expansion_budget() {
    let goal = (0..14).fold(String::from("a"), |term, _| format!("divTrunc({term}, b)"));
    let source =
        format!("spec nested(a: Int, b: Int) {{ {goal} = 3 }}\nproof nested {{ close }}\n");
    let report = inspect(&source);
    let page = &report["cases"][0];
    assert_eq!(page["smt"], "");
    let warning = page["warnings"][0].as_str().unwrap();
    assert!(warning.contains("Signed division expansion"), "{report}");
}
