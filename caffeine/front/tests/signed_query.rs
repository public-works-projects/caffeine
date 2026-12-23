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
    show divEuclid(n, d) = remEuclid(n, d)
        and divTrunc(n, d) = remTrunc(n, d)
        and divFloor(n, d) = modFloor(n, d)
}
proof conventions { close }
";

#[test]
fn all_conventions_export_fixed_zero_before_sign_transforms() {
    let report = inspect(CONVENTIONS);
    let page = &report["cases"][0];
    let smt = page["smt"].as_str().unwrap();
    for expansion in [
        "(ite (= d 0) 0 (div n d))",
        "(ite (= d 0) n (mod n d))",
        "(ite (= d 0) 0 (ite (>= n 0) (div n d) (* -1 (div (* -1 n) d))))",
        "(ite (= d 0) n (ite (>= n 0) (mod n d) (* -1 (mod (* -1 n) d))))",
        "(ite (= d 0) 0 (ite (> d 0) (div n d) (div (* -1 n) (* -1 d))))",
        "(ite (= d 0) n (ite (> d 0) (mod n d) (* -1 (mod (* -1 n) (* -1 d)))))",
    ] {
        assert!(smt.contains(expansion), "{expansion}\n{smt}");
    }
    assert!(!smt.contains("$int."));
    assert!(!smt.contains("(- "));

    let display = page["query"].as_str().unwrap();
    assert!(display.contains("if (d = 0) then 0 else divEuclid(n, d)"));
    assert!(display.contains("if (d = 0) then n else remEuclid(n, d)"));
    assert!(display.contains("if (d > 0) then remEuclid(n, d)"));
    assert_eq!(
        assertions(&snapshot::reopen(display).unwrap()),
        assertions(smt)
    );
}

#[test]
fn literal_zero_exports_direct_values_in_all_conventions() {
    for (op, value) in [
        ("divEuclid", "0"),
        ("remEuclid", "n"),
        ("divTrunc", "0"),
        ("remTrunc", "n"),
        ("divFloor", "0"),
        ("modFloor", "n"),
    ] {
        let source =
            format!("spec claim(n: Int) {{ show {op}(n, -0) = 5 }}\nproof claim {{ close }}\n");
        let report = inspect(&source);
        let page = &report["cases"][0];
        let smt = page["smt"].as_str().unwrap();
        let assertion = format!("(assert (not (= {value} 5)))");
        assert_eq!(assertions(smt), [assertion], "{op}\n{smt}");
        let display = page["query"].as_str().unwrap();
        assert!(display.contains(&format!("({value} = 5)")), "{display}");
        assert_eq!(
            assertions(&snapshot::reopen(display).unwrap()),
            assertions(smt)
        );
    }
}

#[test]
fn nonzero_literals_keep_native_euclid_and_signed_transforms() {
    let source = "spec claim(n: Int) {
    show divEuclid(n, -5) = remEuclid(n, -5)
        and divTrunc(n, -5) = modFloor(n, -5)
}
proof claim { close }
";
    let report = inspect(source);
    let page = &report["cases"][0];
    let smt = page["smt"].as_str().unwrap();
    assert!(smt.contains("(= (div n -5) (mod n -5))"), "{smt}");
    assert!(
        smt.contains("(ite (>= n 0) (div n -5) (* -1 (div (* -1 n) -5)))"),
        "{smt}"
    );
    assert!(
        smt.contains("(ite (> -5 0) (mod n -5) (* -1 (mod (* -1 n) (* -1 -5))))"),
        "{smt}"
    );
    assert!(!smt.contains("(ite (= -5 0)"), "{smt}");
}

#[test]
fn anonymous_snapshot_preserves_raw_division_with_a_zero_divisor() {
    let source = "constant n: Int
spec {
    (divEuclid(n, 0) = remEuclid(n, 0))
    show false
}
";
    let report = inspect(source);
    let page = &report["cases"][0];
    assert_eq!(page["query"], source);
    let smt = page["smt"].as_str().unwrap();
    assert_eq!(assertions(smt), ["(assert (= (div n 0) (mod n 0)))"]);
    assert!(page["warnings"].as_array().unwrap().iter().any(|warning| {
        warning
            .as_str()
            .unwrap()
            .contains("native div and mod have unspecified values")
    }));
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
    assert!(
        smt.contains("(ite (= (ite (= b 0) a (mod a b)) 0) 0"),
        "{smt}"
    );
    assert!(smt.contains("(div (ite (= b 0) a (ite (>= a 0)"), "{smt}");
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
    assert!(display.contains("divFloor(seed[Int], d)"), "{display}");
    let reopened = inspect(display);
    let original_smt = original["smt"]
        .as_str()
        .unwrap()
        .replace("(declare-const d Int)", "(declare-fun d () Int)");
    assert_eq!(reopened["cases"][0]["smt"], original_smt);
}

#[test]
fn signed_operations_nested_in_triggers_block_discovery_and_leave_replay_intact() {
    for (op, extra_binder, divisor) in [
        ("divTrunc", ", d: Int", "d"),
        ("divEuclid", ", d: Int", "d"),
        ("remEuclid", "", "0"),
    ] {
        let source = format!(
            "predicate P(Int)
spec offered(x: Int{extra_binder}) {{
    P({op}(x, {divisor}))
    trigger P({op}(x, {divisor}))
}}
postulate offered
spec target(a: Int) {{
    premise: P(a)
    show P(a)
}}
proof target {{
    allow offered
    close
}}
"
        );
        let report = inspect(&source);
        assert_eq!(report["checked"], true, "{report}");
        let page = &report["cases"][0];
        assert_eq!(page["smt"], "");
        let message = page["warnings"][0].as_str().unwrap();
        assert!(
            message.contains(&format!("Trigger contains {op}")),
            "{report}"
        );
        assert!(message.contains("unsupported in Z3 patterns"), "{report}");
    }
}

#[test]
fn deeply_nested_calls_exhaust_the_shared_expansion_budget() {
    for op in ["divTrunc", "remEuclid"] {
        let goal = (0..14).fold(String::from("a"), |term, _| format!("{op}({term}, b)"));
        let source =
            format!("spec nested(a: Int, b: Int) {{ {goal} = 3 }}\nproof nested {{ close }}\n");
        let report = inspect(&source);
        let page = &report["cases"][0];
        assert_eq!(page["smt"], "");
        let warning = page["warnings"][0].as_str().unwrap();
        assert!(warning.contains("Signed division expansion"), "{report}");
    }
}

#[test]
fn a_copied_user_symbol_named_div_does_not_trigger_the_native_warning() {
    let report = inspect(
        "sort A
function __z3_symbol_646976(A) -> A
constant a: A
spec {
    __z3_symbol_646976(a) = a
    show false
}
",
    );
    let page = &report["cases"][0];
    assert!(page["smt"].as_str().unwrap().contains("(div a)"));
    assert_eq!(page["warnings"], serde_json::json!([]));
}
