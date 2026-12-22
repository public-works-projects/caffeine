use caffeine_front::{parser::parse, service::check_source, warnings};
use caffeine_kernel::syntax::{BranchTest, DeclKind, ProofKind};
use serde_json::Value;
use std::fmt::Write;

fn source(guards: &[&str]) -> String {
    let mut input =
        "spec sample(n: Int, m: Int, b: Bool) { show true }\nproof sample {\n    cases {\n"
            .to_owned();
    for guard in guards {
        writeln!(input, "        {guard} {{ close }}").unwrap();
    }
    input.push_str("        _ { close }\n    }\n}");
    input
}

#[test]
fn repeated_and_stronger_order_guards_point_to_the_first_covering_line() {
    let input = source(&["n <= 0", "b or n < m", "n < 0", "b or (n < m)", "0 > n"]);
    let reply: Value = serde_json::from_str(&check_source(&input)).unwrap();
    assert_eq!(reply["checked"], true, "{reply}");
    assert_eq!(
        reply["warnings"],
        serde_json::json!([
            "Line 6: ordered cases guard is shadowed by the guard on line 4.",
            "Line 7: ordered cases guard is shadowed by the guard on line 5.",
            "Line 8: ordered cases guard is shadowed by the guard on line 4.",
        ])
    );
}

#[test]
fn reverse_implications_different_operands_and_fallback_are_quiet() {
    for input in [
        source(&["n < 0", "n <= 0", "m < 0", "0 < n"]),
        source(&["b", "not b"]),
        source(&["n < 0", "n <= 0"]).replace("show true", "show n > 0"),
    ] {
        let document = parse(&input).unwrap();
        assert!(warnings(&document, None).is_empty(), "{input}");
    }
}

#[test]
fn covered_arms_are_still_checked() {
    let input = source(&["n <= 0", "n < 0"]).replace(
        "n < 0 { close }",
        "n < 0 {\n            use missing\n            close\n        }",
    );
    let reply: Value = serde_json::from_str(&check_source(&input)).unwrap();
    assert_eq!(reply["status"], "input-error", "{reply}");
    assert!(
        reply["error"]["message"]
            .as_str()
            .unwrap()
            .contains("unknown fact 'missing'")
    );
}

#[test]
fn diagnostics_skip_an_oversized_ordered_split() {
    let mut document = parse(&source(&["b"])).unwrap();
    let DeclKind::Theorem { proof, .. } = &mut document.decls.last_mut().unwrap().kind else {
        panic!("expected a spec");
    };
    let ProofKind::Guarded {
        test: BranchTest::Cases(guards),
        arms,
        ..
    } = &mut proof.kind
    else {
        panic!("expected ordered cases");
    };
    let fallback = arms.pop().unwrap();
    let oversized = BranchTest::MAX_TESTS + 1;
    arms.resize(oversized, arms[0].clone());
    guards.resize(oversized, guards[0].clone());
    arms.push(fallback);
    assert!(warnings(&document, None).is_empty());
}
