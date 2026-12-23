#![forbid(unsafe_code)]
use caffeine_front::{parser::parse, service::check_source};
use serde_json::Value;

fn status(text: &str, expected: &str) {
    let checked: Value = serde_json::from_str(&check_source(text)).unwrap();
    assert_eq!(checked["status"], expected, "{text}\n{checked}");
}
#[test]
fn links_work_in_both_directions_without_a_solver() {
    for (tag, order) in [("Less", "a < b"), ("Equal", "a = b"), ("Greater", "b < a")] {
        let eq = format!("compare(a, b) = {tag}");
        for (premise, goal) in [(eq.as_str(), order), (order, eq.as_str())] {
            let text = format!(
                "spec link(a: Int, b: Int) {{ {premise} implies {goal} }}\nproof link {{ close }}"
            );
            status(&text, "checked");
            let doc = parse(&text).unwrap();
            let reports = caffeine_kernel::check(&doc.decls, None).unwrap();
            assert_eq!(reports.len(), 1);
            assert!(reports[0].axioms.is_empty());
            assert!(
                reports[0]
                    .direct
                    .iter()
                    .any(|n| n.starts_with("$ordering."))
            );
        }
    }
    status(
        "spec wrong(a: Int, b: Int) { compare(a,b) = Less implies b < a }\nproof wrong { close }",
        "open",
    );
}

#[test]
fn a_definition_and_its_checked_equation_are_ordinary_terms() {
    let source = "def orderOf(n: Int) -> Ordering {
    orderOf(n) = compare(n, 0)
}
spec sign(n: Int) {
    n < 0 implies orderOf(n) = Less
}
proof sign {
    use compare(n, 0)
    use orderOf(n)
    close
}";
    status(source, "checked");
    status(
        &source.replace("orderOf(n) = Less", "orderOf(n) = Greater"),
        "open",
    );
    for call in [
        "compare(true, 0)",
        "compare(0.0, 0.0)",
        "compare(n)",
        "compare(n, n, n)",
    ] {
        status(&source.replacen("compare(n, 0)", call, 1), "input-error");
    }
}

#[test]
fn automatic_links_require_the_full_unaltered_checked_bundle() {
    use caffeine_kernel::syntax::{DeclKind, ProofKind, ordering};
    let source = "spec example(a: Int, b: Int) { compare(a, b) = Less implies a < b }
proof example { close }";
    let mut doc = parse(source).unwrap();
    let key = ordering::laws::LINKS[0];
    let fake = doc.decls.iter_mut().find(|decl| decl.name == key).unwrap();
    let DeclKind::Theorem { proof, .. } = &mut fake.kind else {
        panic!()
    };
    proof.kind = ProofKind::Todo;
    assert!(ordering::split(&doc.decls).is_none());
    assert!(caffeine_kernel::check(&doc.decls, Some("example")).is_err());
    assert!(caffeine_kernel::check(&ordering::laws::declarations(), None).is_err());
}

#[test]
fn only_the_selected_constructor_refines_an_ordinary_call() {
    let source = "function other(Int, Int) -> Ordering
spec test(a: Int, b: Int) { true }
proof test {
    match other(a,b) {
        Less { close other(a,b) = Less }
        Equal { close other(a,b) = Equal }
        Greater { close other(a,b) = Greater }
    }
    close
}";
    status(source, "checked");
    status(
        &source.replace("close other(a,b) = Less", "close a < b"),
        "open",
    );
    status(
        &source.replace("close other(a,b) = Less", "close other(a,b) = Equal"),
        "open",
    );
}
