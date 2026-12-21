use super::*;

#[test]
fn generated_statement_limits_are_shared_by_replay_and_inspection() {
    let mut target = theorem(vec![], Expr::False, vec![], false);
    let DeclKind::Theorem { requires, .. } = &mut target.kind else {
        panic!("expected theorem");
    };
    *requires = (0..300).map(|i| (format!("h{i}"), Expr::False)).collect();
    let source = [decl("A", DeclKind::Sort), target];
    let inspected = close_cases(&source, "target").unwrap_err();
    let checked = check(&source, Some("target")).unwrap_err();
    assert_eq!(inspected.message, checked.message);
    assert!(
        inspected
            .message
            .contains("typed expression size or depth limit")
    );
}

#[test]
fn a_use_argument_remains_invalid_when_a_definition_erases_its_quantifier() {
    let erase = decl(
        "erase",
        DeclKind::Def(
            vec![
                Param {
                    name: "b".into(),
                    sort: "Bool".into(),
                },
                param("x"),
            ],
            "A".into(),
            vec![Equation {
                pos: POS,
                lhs: app("erase", vec![name("b"), name("x")]),
                rhs: name("x"),
            }],
        ),
    );
    let item = Use {
        args: vec![app("erase", vec![all("x", Expr::False), name("a")])],
        ..use_with("allP", &[], &[])
    };
    let source = [
        decl("A", DeclKind::Sort),
        predicate("P"),
        erase,
        decl(
            "allP",
            DeclKind::Axiom(vec![param("x")], predicate_on("P", "x")),
        ),
        theorem(vec![], predicate_on("P", "a"), vec![item], true),
    ];
    let inspected = close_cases(&source, "target").unwrap_err();
    let checked = check(&source, Some("target")).unwrap_err();
    assert_eq!(inspected.message, checked.message);
    assert!(inspected.message.contains("use arguments must be ground"));
}
