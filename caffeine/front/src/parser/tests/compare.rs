use super::{app, named, parse};
use caffeine_kernel::syntax::{BranchTest, Comparison, DeclKind, Proof, ProofKind, ProofLine};

fn comparison_source(arms: &str) -> String {
    format!(
        "spec t(x: Int, y: Int) {{ show x = x }}\nproof t {{ match compare(x, y) {{ {arms} }} close }}"
    )
}

fn theorem(document: &super::super::Document) -> &Proof {
    let declaration = document.decls.iter().find(|decl| decl.name == "t").unwrap();
    let DeclKind::Theorem { proof, .. } = &declaration.kind else {
        panic!("expected theorem");
    };
    proof
}

#[test]
fn comparison_arms_keep_each_of_the_six_source_orders() {
    use Comparison::{Equal, Greater, Less};
    for expected in [
        [Less, Equal, Greater],
        [Less, Greater, Equal],
        [Equal, Less, Greater],
        [Equal, Greater, Less],
        [Greater, Less, Equal],
        [Greater, Equal, Less],
    ] {
        let body = expected.map(|tag| format!("{} {{}}", tag.name())).join(" ");
        let source = comparison_source(&body);
        let document = parse(&source).unwrap();
        let ProofKind::Guarded {
            prefix,
            test: BranchTest::Compare { left, right, order },
            arms,
            close: true,
        } = &theorem(&document).kind
        else {
            panic!("expected comparison match");
        };
        assert!(prefix.is_empty());
        assert_eq!(**left, named("x"));
        assert_eq!(**right, named("y"));
        assert_eq!(*order, expected);
        assert_eq!(arms.len(), 3);
        for (index, tag) in expected.into_iter().enumerate() {
            assert_eq!(document.slots[index].case.as_deref(), Some(tag.name()));
            assert!(document.slots[index].complete);
            let header = document.arm_span("t", &[index]).unwrap();
            assert_eq!(&source[header.clone()], tag.name());
            assert_eq!(document.point_at(header.start).unwrap().path, [index]);
        }
        let rank = document
            .decls
            .iter()
            .find(|decl| decl.name == "$int.lt")
            .unwrap();
        assert_eq!(
            rank.kind,
            DeclKind::Function(vec!["Int".into(), "Int".into()], "Bool".into())
        );
    }
}

#[test]
fn comparison_match_can_follow_a_common_prefix_and_use_an_ordinary_compare_function() {
    let source = "function compare(Int) -> Int
spec t(x: Int, y: Int) { show x = x }
proof t {
    allow shared
    use ready(compare(x))
    close x = x
    match compare(compare(x),
        y) {
        Greater { close }
        Equal {}
        Less {}
    }
    close
}
";
    let document = parse(source).unwrap();
    let ProofKind::Guarded {
        prefix,
        test: BranchTest::Compare { left, .. },
        arms,
        ..
    } = &theorem(&document).kind
    else {
        panic!("expected comparison match");
    };
    assert_eq!(**left, app("compare", vec![named("x")]));
    assert!(matches!(
        prefix.as_slice(),
        [ProofLine::Use(_), ProofLine::Check { .. }]
    ));
    assert!(matches!(
        arms[0].proof.kind,
        ProofKind::Close { complete: true, .. }
    ));
    assert!(matches!(
        arms[1].proof.kind,
        ProofKind::Close {
            complete: false,
            ..
        }
    ));
    let guard = document.guard_span("t", 0).unwrap();
    assert_eq!(&source[guard.clone()], "compare(compare(x),\n        y)");
    assert!(document.guard_span("t", 1).is_none());
    let before_split = document.point_at(guard.start).unwrap();
    assert!(before_split.path.is_empty());
    assert_eq!(before_split.lines, 2);
    for slot in &document.slots {
        assert_eq!(slot.allows.iter().next().unwrap().1, "shared");
    }
    assert_eq!(document.slots[0].case, None);
    assert_eq!(document.slots[0].check, Some(0));
}

#[test]
fn compare_is_still_a_valid_datatype_parameter_and_arm_identifier() {
    let source = "data Outcome = Less | Equal | Greater
spec t(compare: Outcome) { show compare = compare }
proof t { match compare { Less {} Equal {} Greater {} } close }
";
    let document = parse(source).unwrap();
    assert!(
        matches!(&theorem(&document).kind, ProofKind::Match { var, cases, close: true }
        if var == "compare" && cases.len() == 3)
    );
    assert!(document.guard_span("t", 0).is_none());
    assert!(!document.decls.iter().any(|decl| decl.name == "$int.lt"));
}

#[test]
fn comparison_match_rejects_invalid_patterns_and_wrong_operand_counts() {
    for (body, phrase) in [
        ("Less {} Equal {}", "missing comparison arm `Greater`"),
        (
            "Less {} Less {} Greater {}",
            "repeated comparison arm `Less`",
        ),
        ("Less {} Equal {} Grater {}", "as a comparison arm"),
        ("Less(v) {} Equal {} Greater {}", "do not take field names"),
    ] {
        let error = parse(&comparison_source(body)).unwrap_err();
        assert!(error.message.contains(phrase), "{error:?}");
    }
    for arguments in ["", "x", "x, y, x"] {
        let source = comparison_source("Less {} Equal {} Greater {}").replace("x, y", arguments);
        assert!(parse(&source).is_err(), "{source}");
    }
}
