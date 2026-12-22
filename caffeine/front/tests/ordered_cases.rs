//! R-TERM-04 TERM-SPLIT. Each ordered case sees only its own search path.
#![forbid(unsafe_code)]

use caffeine_front::{
    parser::parse,
    service::{check_source, scope_source},
};
use caffeine_kernel::{
    check, close_cases,
    syntax::{BranchTest, DeclKind, ProofKind},
};
use serde_json::{Value, json};

const SOURCE: &str = "predicate P(Int)
predicate Q(Int)
predicate Ready(Int)
predicate Done(Int)
spec seed(x: Int) { Ready(x) }
postulate seed
spec first(x: Int) { (Ready(x) and P(x)) implies Done(x) }
postulate first
spec second(x: Int) { (Ready(x) and not (P(x)) and Q(x)) implies Done(x) }
postulate second
spec fallback(x: Int) { (Ready(x) and not (P(x)) and not (Q(x))) implies Done(x) }
postulate fallback
spec result(x: Int) { Done(x) }
proof result {
    allow seed
    use seed(x)
    // λ makes byte offsets differ from character offsets.
    cases {
        P(x) {
            .
            use first(x)
            close
        }
        Q(x) {
            use second(x)
        }
        _ {
            use fallback(x)
        }
    }
    close
}";

fn reply(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn open_arm(source: &str, arm: &str) {
    let result = reply(source);
    assert_eq!(result["status"], "open", "{source}\n{result}");
    assert_eq!(result["error"]["case"], arm, "{source}\n{result}");
}

#[test]
fn exact_ordered_guards_and_the_shared_prefix_support_all_three_arms() {
    let doc = parse(SOURCE).unwrap();
    let checked = check(&doc.decls, Some("result")).unwrap();
    assert_eq!(checked[0].axioms, ["fallback", "first", "second", "seed"]);
    let cases = close_cases(&doc.decls, "result").unwrap();
    let names: Vec<_> = cases.iter().map(|case| case.goal.case.as_deref()).collect();
    assert_eq!(names, [Some("case 1"), Some("case 2"), Some("_")]);
    assert!(cases.iter().all(|case| case.open.is_none()));

    let without_prefix = SOURCE.replace("    use seed(x)\n", "");
    open_arm(&without_prefix, "case 1");
    let without_shared_close = SOURCE.replace("    close\n}", "}");
    open_arm(&without_shared_close, "case 2");
}

#[test]
fn moving_a_guard_to_the_front_loses_the_earlier_failure() {
    let moved = SOURCE
        .replace(
            "P(x) {\n            .\n            use first(x)",
            "Q(x) {\n            .\n            use second(x)",
        )
        .replace(
            "Q(x) {\n            use second(x)\n",
            "P(x) {\n            use first(x)\n",
        );
    open_arm(&moved, "case 1");
}

#[test]
fn even_an_unconditional_fact_from_a_sibling_cannot_close_the_fallback() {
    let edited = SOURCE
        .replace("(Ready(x) and P(x)) implies Done(x)", "Done(x)")
        .replace("            use fallback(x)\n", "");
    open_arm(&edited, "_");
}

fn inspect_at(marker: &str) -> Value {
    let offset = SOURCE.find(marker).unwrap();
    let scope: Value = serde_json::from_str(&scope_source(SOURCE, offset)).unwrap();
    assert_eq!(scope["status"], "scope", "{scope}");
    assert!(scope["error"].is_null(), "{scope}");
    scope
}

fn span_of(guard: &str) -> Value {
    let start = SOURCE.find(&format!("{guard} {{")).unwrap();
    json!({"start": start, "end": start + guard.len()})
}

#[test]
fn each_cursor_guard_points_to_the_exact_originating_expression() {
    let rows = [
        ("use first(x)", "case 1", &[("P(x)", "P(x)")][..]),
        (
            "use second(x)",
            "case 2",
            &[("(P(x) implies false)", "P(x)"), ("Q(x)", "Q(x)")][..],
        ),
        (
            "use fallback(x)",
            "_",
            &[
                ("(P(x) implies false)", "P(x)"),
                ("(Q(x) implies false)", "Q(x)"),
            ][..],
        ),
    ];
    for (marker, name, expected) in rows {
        let scope = inspect_at(marker);
        assert_eq!(scope["path"], json!([name]));
        let facts = scope["facts"].as_array().unwrap();
        assert_eq!(facts.len(), 1 + expected.len(), "{scope}");
        let prefix = SOURCE.find("use seed(x)").unwrap();
        assert_eq!(facts[0]["kind"], "use");
        assert_eq!(
            facts[0]["span"],
            json!({"start": prefix, "end": prefix + "use seed(x)".len()})
        );
        for (fact, (statement, guard)) in facts[1..].iter().zip(expected) {
            assert_eq!(fact["kind"], "guard", "{scope}");
            assert_eq!(fact["text"], *statement, "{scope}");
            assert_eq!(fact["span"], span_of(guard), "{scope}");
            assert_eq!(fact["local_to_goal"], false, "{scope}");
        }
        let offers = scope["allows"].as_array().unwrap();
        if name == "case 1" {
            assert!(offers.is_empty(), "{scope}");
        } else {
            assert_eq!(offers.len(), 1, "{scope}");
            assert_eq!(offers[0]["name"], "seed", "{scope}");
        }
    }
}

#[test]
fn the_parser_requires_one_final_fallback_after_at_least_one_guard() {
    let declaration = "predicate P(Int)\nspec result(x: Int) { true }";
    for arms in [
        "P(x) { close }",
        "_ { close }",
        "_ { close }\n        P(x) { close }",
        "P(x) { close }\n        _ { close }\n        _ { close }",
    ] {
        let source =
            format!("{declaration}\nproof result {{\n    cases {{\n        {arms}\n    }}\n}}");
        assert!(
            parse(&source).is_err(),
            "accepted malformed cases:\n{source}"
        );
    }
}

#[test]
fn kernel_rejects_missing_or_forged_fallbacks_in_a_parsed_tree() {
    let source = "predicate P(Int)
spec result(x: Int) { true }
proof result {
    cases {
        P(x) { close }
        _ { close }
    }
}";
    assert_eq!(reply(source)["status"], "checked");
    for count in [1, 3] {
        let mut doc = parse(source).unwrap();
        let DeclKind::Theorem { proof, .. } = &mut doc.decls.last_mut().unwrap().kind else {
            unreachable!("result is a proof");
        };
        let ProofKind::Guarded {
            test: BranchTest::Cases(guards),
            arms,
            ..
        } = &mut proof.kind
        else {
            unreachable!("result uses ordered cases");
        };
        assert_eq!(guards.len(), 1);
        assert_eq!(arms.len(), 2);
        arms.resize(count, arms.last().unwrap().clone());
        assert!(check(&doc.decls, None).is_err(), "{count} arms");
        assert!(close_cases(&doc.decls, "result").is_err(), "{count} arms");
    }
}
