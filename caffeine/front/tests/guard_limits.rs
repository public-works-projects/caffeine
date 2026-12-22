#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::scope_source};
use caffeine_kernel::{check, close_cases, syntax::BranchTest};
use serde_json::{Value, json};

#[test]
fn the_kernel_limits_ordered_forks_even_with_empty_bodies() {
    for count in [BranchTest::MAX_TESTS, BranchTest::MAX_TESTS + 1] {
        let arms = "p { } ".repeat(count);
        let source = format!(
            "spec demo(p: Bool) {{ true }}\nproof demo {{ cases {{ {arms}_ {{ }} }} close }}"
        );
        let doc = parse(&source).unwrap();
        let result = check(&doc.decls, None);
        if count == BranchTest::MAX_TESTS {
            result.unwrap();
            assert_eq!(close_cases(&doc.decls, "demo").unwrap().len(), count + 1);
        } else {
            assert!(
                result
                    .unwrap_err()
                    .message
                    .contains("too many ordered tests")
            );
            assert!(close_cases(&doc.decls, "demo").is_err());
        }
    }
}

#[test]
fn a_bad_guard_keeps_the_written_path_without_exporting_assumptions() {
    let source = "spec demo(p: Bool, x: Int) { true }
proof demo {
    cases {
        p { }
        x { }
        _ { close }
    }
    close
}";
    let doc = parse(source).unwrap();
    let error = check(&doc.decls, None).unwrap_err();
    assert_eq!(error.pos.line, 5);
    assert!(error.message.contains("sort Bool"));
    let at = source.find("close").unwrap();
    let scope: Value = serde_json::from_str(&scope_source(source, at)).unwrap();
    assert_eq!(scope["path"], json!(["_"]));
    assert_eq!(scope["facts"], json!([]));
    assert_eq!(scope["error"], "expected a formula of sort Bool, found Int");
}

#[test]
fn a_large_early_test_is_charged_again_on_every_later_path() {
    // Boolean conditional lowering shares nodes but visits its condition
    // in both polarities. The first guard fits alone, even when negated.
    let test = (0..13).fold("p".to_owned(), |s, _| {
        format!("if ({s}) then true else false")
    });
    for count in [0, 32] {
        let later = "p { } ".repeat(count);
        let source = format!(
            "spec demo(p: Bool) {{ true }}\nproof demo {{ cases {{ {test} {{ }} {later}_ {{ }} }} close }}"
        );
        let doc = parse(&source).unwrap();
        let result = check(&doc.decls, None);
        if count == 0 {
            assert_eq!(close_cases(&doc.decls, "demo").unwrap().len(), 2);
        } else {
            assert!(
                result
                    .unwrap_err()
                    .message
                    .contains("combined branch guard size limit")
            );
        }
    }
}
