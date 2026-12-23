//! R-TERM-04 TERM-COMPARE. Each arm gets the exact comparison it names.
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

const TAGS: [&str; 3] = ["Less", "Equal", "Greater"];
const FACTS: [&str; 3] = ["a < b", "a = b", "b < a"];

const TRIVIAL: &str = "spec result(a: Int, b: Int) { true }
proof result {
    match compare(a, b) {
        Less { close }
        Equal { close }
        Greater { close }
    }
}";

fn source(order: [usize; 3]) -> String {
    let arms = order.map(|tag| {
        let local = if tag == 0 { "\n            close" } else { "" };
        format!(
            "        {} {{\n            close {}{local}\n        }}",
            TAGS[tag], FACTS[tag]
        )
    });
    format!(
        "spec result(a: Int, b: Int) {{ true }}
proof result {{
    // λ makes these UTF-8 byte offsets differ from character offsets.
    match compare(a, b) {{
{}
    }}
    close
}}",
        arms.join("\n")
    )
}

fn reply(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

#[test]
fn every_source_order_replays_each_exact_fact_and_keeps_case_order() {
    for permutation in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let source = source(permutation);
        let result = reply(&source);
        assert_eq!(result["status"], "checked", "{permutation:?}\n{result}");
        let doc = parse(&source).unwrap();
        let cases = close_cases(&doc.decls, "result").unwrap();
        let names: Vec<_> = cases.iter().map(|case| case.goal.case.as_deref()).collect();
        assert_eq!(names, permutation.map(|tag| Some(TAGS[tag])));
        assert!(cases.iter().all(|case| case.open.is_none()));
    }
}

#[test]
fn each_arm_rejects_the_wrong_fact_and_the_shared_close_is_required() {
    let source = source([0, 1, 2]);
    for (tag, wrong) in [(0, "b < a"), (1, "a < b"), (2, "a = b")] {
        let changed = source.replacen(
            &format!("close {}", FACTS[tag]),
            &format!("close {wrong}"),
            1,
        );
        let result = reply(&changed);
        assert_eq!(result["status"], "open", "{changed}\n{result}");
        assert_eq!(result["error"]["case"], TAGS[tag], "{result}");
    }
    let no_shared = source.replace("    close\n}", "}");
    let result = reply(&no_shared);
    assert_eq!(result["status"], "open", "{result}");
    assert_eq!(result["error"]["case"], "Equal", "{result}");
}

#[test]
fn cursor_shows_the_arm_equality_and_its_checked_consequence() {
    let source = source([2, 0, 1]);
    let comparison = "compare(a, b)";
    let start = source.find(comparison).unwrap();
    let span = json!({"start": start, "end": start + comparison.len()});
    for (tag, statement) in TAGS.into_iter().zip(FACTS) {
        let offset = source.find(&format!("close {statement}")).unwrap();
        let scope: Value = serde_json::from_str(&scope_source(&source, offset)).unwrap();
        assert_eq!(scope["status"], "scope", "{scope}");
        assert_eq!(scope["path"], json!([tag]), "{scope}");
        assert!(scope["error"].is_null(), "{scope}");
        let facts = scope["facts"].as_array().unwrap();
        assert_eq!(facts.len(), 2, "{scope}");
        assert_eq!(facts[0]["text"], format!("(compare(a, b) = {tag})"));
        let pattern = source.find(&format!("{tag} {{")).unwrap();
        assert_eq!(facts[0]["span"], json!(pattern..pattern + tag.len()));
        let fact = &facts[1];
        assert_eq!(fact["kind"], "guard", "{scope}");
        assert_eq!(fact["text"], format!("({statement})"), "{scope}");
        assert_eq!(fact["span"], span, "{scope}");
        assert_eq!(fact["local_to_goal"], false, "{scope}");
    }
}

#[test]
fn comparison_operands_see_prefix_witnesses_but_not_witnesses_from_an_arm() {
    let body = source([0, 1, 2])
        .replace("result(a: Int, b: Int)", "result(b: Int)")
        .replace("proof result {\n", "proof result {\n    use pick with a\n");
    let source = format!("spec pick {{ exists v: Int. v = 0 }}\npostulate pick\n{body}");
    assert_eq!(reply(&source)["status"], "checked");

    let late = source
        .replace("    use pick with a\n", "")
        .replace("Less {\n", "Less {\n            use pick with a\n");
    parse(&late).expect("the scope error belongs to replay");
    let result = reply(&late);
    assert_eq!(result["status"], "input-error", "{late}\n{result}");
}

#[test]
fn the_kernel_type_checks_both_operands_even_if_each_arm_closes_trivially() {
    for operand in ["a", "b"] {
        let body = TRIVIAL.replace(&format!("{operand}: Int"), &format!("{operand}: A"));
        let source = format!("sort A\n{body}");
        parse(&source).expect("sort checking belongs to replay");
        let result = reply(&source);
        assert_eq!(result["status"], "input-error", "{source}\n{result}");
    }
}

#[test]
fn replay_checks_the_arms_against_the_returned_datatype() {
    let datatype = "data Outcome = Start | Middle | End
spec result(outcome: Outcome) { outcome = outcome }
proof result {
    match outcome {
        Start { close }
        Middle { close }
        End { close }
    }
}";
    assert_eq!(reply(datatype)["status"], "checked");
    for broken in [
        TRIVIAL.replace("        Greater { close }\n", ""),
        TRIVIAL.replace("Greater {", "Equal {"),
        TRIVIAL.replace("Greater {", "Grater {"),
        TRIVIAL.replace("Greater {", "Greater(k) {"),
    ] {
        assert!(
            reply(&broken)["status"] == "input-error",
            "accepted malformed comparison:\n{broken}"
        );
    }
}

fn rejects_replay_and_inspection(decls: &[caffeine_kernel::syntax::Decl], description: &str) {
    assert!(
        check(decls, Some("result")).is_err(),
        "replayed {description}"
    );
    assert!(
        close_cases(decls, "result").is_err(),
        "inspected {description}"
    );
}

#[test]
fn replay_validates_forged_tags_and_arm_counts_directly() {
    assert_eq!(reply(TRIVIAL)["status"], "checked");
    let original = parse(TRIVIAL).unwrap();
    for defect in [
        "missing tag",
        "extra tag",
        "duplicate tag",
        "missing arm",
        "extra arm",
    ] {
        let mut decls = original.decls.clone();
        let DeclKind::Theorem { proof, .. } = &mut decls.last_mut().unwrap().kind else {
            unreachable!("result is a proof");
        };
        let ProofKind::Guarded {
            test: BranchTest::Match {
                patterns: order, ..
            },
            arms,
            ..
        } = &mut proof.kind
        else {
            unreachable!("result uses comparison matching");
        };
        assert_eq!(
            order
                .iter()
                .map(|(tag, _)| tag.as_str())
                .collect::<Vec<_>>(),
            TAGS
        );
        match defect {
            "missing tag" => order.truncate(2),
            "extra tag" => order.push(order[0].clone()),
            "duplicate tag" => order[2] = order[1].clone(),
            "missing arm" => arms.truncate(2),
            "extra arm" => arms.push(arms[0].clone()),
            _ => unreachable!(),
        }
        rejects_replay_and_inspection(&decls, defect);
    }
}

#[test]
fn replay_requires_the_synthetic_integer_less_than_rank() {
    let original = parse(TRIVIAL).unwrap();
    let index = original
        .decls
        .iter()
        .position(|decl| decl.name == "$int.lt")
        .unwrap();
    assert_eq!(
        original.decls[index].kind,
        DeclKind::Function(vec!["Int".into(), "Int".into()], "Bool".into())
    );
    let mut missing = original.decls.clone();
    missing.remove(index);
    rejects_replay_and_inspection(&missing, "missing $int.lt");
    for (args, result) in [
        (&["Int"][..], "Bool"),
        (&["Int", "Bool"][..], "Bool"),
        (&["Int", "Int"][..], "Int"),
    ] {
        let mut decls = original.decls.clone();
        decls[index].kind = DeclKind::Function(
            args.iter().map(|arg| (*arg).into()).collect(),
            result.into(),
        );
        rejects_replay_and_inspection(&decls, &format!("$int.lt {args:?} -> {result}"));
    }
}
