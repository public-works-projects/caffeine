use super::*;
use crate::syntax::Constructor;

fn equation(lhs: Expr, rhs: Expr) -> Equation {
    Equation { pos: POS, lhs, rhs }
}

fn equal(left: Expr, right: Expr) -> Expr {
    Expr::Eq(Box::new(left), Box::new(right))
}

fn pick() -> Decl {
    decl(
        "pick",
        DeclKind::Def(
            vec![param("x"), param("y")],
            "A".into(),
            vec![equation(app("pick", vec![name("x"), name("y")]), name("x"))],
        ),
    )
}

#[test]
fn a_definition_stays_opaque_in_the_goal_and_use_argument_until_named() {
    let a = name("a");
    let inner = app("pick", vec![a.clone(), a.clone()]);
    let outer = app("pick", vec![a.clone(), inner.clone()]);
    let goal = app("P", vec![outer.clone()]);
    let source_use = Use {
        args: vec![inner.clone()],
        ..use_with("allP", &[], &[])
    };
    let mut source = [
        decl("A", DeclKind::Sort),
        predicate("P"),
        pick(),
        decl(
            "allP",
            DeclKind::Axiom(vec![param("x")], predicate_on("P", "x")),
        ),
        theorem(vec![], goal.clone(), vec![source_use.clone()], true),
    ];
    let open = &close_cases(&source, "target").unwrap()[0];
    assert!(open.open.is_some());
    assert!(open.steps.is_empty());
    assert_eq!(open.goal.goal, goal);
    assert_eq!(
        open.goal.instances,
        [(POS, "allP".into(), vec![app("P", vec![inner.clone()])])]
    );

    let first = use_with("pick_eq", &["a", "a"], &[]);
    let second = Use {
        pos: Pos { line: 5, column: 4 },
        args: vec![a.clone(), inner],
        ..use_with("pick_eq", &[], &[])
    };
    source[4] = theorem(vec![], goal, vec![source_use, first, second.clone()], true);
    let closed = &close_cases(&source, "target").unwrap()[0];
    assert!(closed.open.is_none());
    assert_eq!(
        closed.goal.instances[2],
        (second.pos, "pick_eq".into(), vec![equal(outer, a)])
    );
    assert_eq!(check(&source, None).unwrap()[0].direct, ["allP", "pick_eq"]);
    assert_eq!(check(&source, None).unwrap()[0].axioms, ["allP"]);
}

fn head_or() -> Decl {
    let list = Param {
        name: "xs".into(),
        sort: "List".into(),
    };
    decl(
        "headOr",
        DeclKind::Def(
            vec![list, param("otherwise")],
            "A".into(),
            vec![
                equation(
                    app("headOr", vec![name("nil"), name("default")]),
                    name("default"),
                ),
                equation(
                    app(
                        "headOr",
                        vec![app("cons", vec![name("x"), name("rest")]), name("default")],
                    ),
                    app("headOr", vec![name("rest"), name("x")]),
                ),
            ],
        ),
    )
}

fn list() -> Decl {
    decl(
        "List",
        DeclKind::Data(vec![
            Constructor {
                name: "nil".into(),
                fields: vec![],
            },
            Constructor {
                name: "cons".into(),
                fields: vec!["A".into(), "List".into()],
            },
        ]),
    )
}

#[test]
fn recursive_clauses_require_separate_explicit_instances() {
    let goal = equal(
        app(
            "headOr",
            vec![app("cons", vec![name("a"), name("nil")]), name("fallback")],
        ),
        name("a"),
    );
    let clauses = [
        use_with("headOr_cons", &["a", "nil", "fallback"], &[]),
        use_with("headOr_nil", &["a"], &[]),
    ];
    let mut source = [
        decl("A", DeclKind::Sort),
        list(),
        decl("fallback", DeclKind::Function(vec![], "A".into())),
        head_or(),
        theorem(vec![], goal.clone(), clauses.to_vec(), true),
    ];
    let checked = &close_cases(&source, "target").unwrap()[0];
    assert!(checked.open.is_none());
    assert_eq!(
        checked.goal.definitions["headOr"],
        ["headOr_nil", "headOr_cons"]
    );
    assert_eq!(
        check(&source, None).unwrap()[0].direct,
        ["headOr_cons", "headOr_nil"]
    );
    for clause in &clauses {
        source[4] = theorem(vec![], goal.clone(), vec![clause.clone()], true);
        assert!(close_cases(&source, "target").unwrap()[0].open.is_some());
        assert!(check(&source, None).is_err());
    }
}

fn quantified_agreement() -> Vec<Decl> {
    vec![
        decl("A", DeclKind::Sort),
        predicate("P"),
        predicate("Q"),
        decl(
            "agree",
            DeclKind::Def(
                vec![param("e")],
                "Bool".into(),
                vec![equation(
                    predicate_on("agree", "e"),
                    all("x", agreement_body("x")),
                )],
            ),
        ),
    ]
}

fn agreement_body(x: &str) -> Expr {
    imp(predicate_on("P", x), predicate_on("Q", x))
}

#[test]
fn quantified_directions_bind_in_order_and_backward_exports_guarded_facts() {
    let mut source = quantified_agreement();
    source.push(theorem(
        vec![("h", predicate_on("agree", "a"))],
        agreement_body("a"),
        vec![use_with("agree_forward", &["a", "a"], &[])],
        true,
    ));
    assert!(check(&source, None).is_ok());
    let _ = source.pop();
    source.push(theorem(
        vec![("h", all("x", agreement_body("x")))],
        predicate_on("agree", "a"),
        vec![
            use_with("agree_backward", &["a"], &["w"]),
            use_with("h", &["w"], &[]),
        ],
        true,
    ));
    let closed = &close_cases(&source, "target").unwrap()[0];
    assert!(closed.open.is_none());
    assert_eq!(closed.goal.locals["w"], "A");
    assert_eq!(
        closed.goal.definitions["agree"],
        ["agree_forward", "agree_backward"]
    );
    let guard = Box::new(predicate_on("agree", "a"));
    assert_eq!(
        closed.goal.instances[0].2,
        [
            Expr::Or(guard.clone(), Box::new(predicate_on("P", "w"))),
            Expr::Or(guard, Box::new(imp(predicate_on("Q", "w"), Expr::False))),
        ]
    );
    assert_eq!(closed.goal.instances[1].2, [agreement_body("w")]);
    assert_eq!(check(&source, None).unwrap()[0].direct, ["agree_backward"]);
}

#[test]
fn derived_spec_names_cannot_replace_or_be_replaced_by_a_source_declaration() {
    let conflict = decl("pick_eq", DeclKind::Axiom(vec![], Expr::False));
    let mut source = [
        decl("A", DeclKind::Sort),
        conflict,
        pick(),
        theorem(vec![], Expr::False, vec![], true),
    ];
    let error = close_cases(&source, "target").unwrap_err().message;
    assert!(error.contains("derived spec 'pick_eq' is already declared"));
    assert_eq!(check(&source, None).unwrap_err().message, error);
    source.swap(1, 2);
    let error = close_cases(&source, "target").unwrap_err().message;
    assert!(error.contains("duplicate declaration 'pick_eq'"));
    assert_eq!(check(&source, None).unwrap_err().message, error);
}

#[test]
fn a_leading_existential_can_be_introduced_by_a_backward_instance() {
    let some = decl(
        "some",
        DeclKind::Def(
            vec![],
            "Bool".into(),
            vec![equation(
                name("some"),
                imp(
                    all("x", imp(predicate_on("P", "x"), Expr::False)),
                    Expr::False,
                ),
            )],
        ),
    );
    let source = [
        decl("A", DeclKind::Sort),
        predicate("P"),
        some,
        theorem(
            vec![("h", predicate_on("P", "a"))],
            name("some"),
            vec![use_with("some_backward", &["a"], &[])],
            true,
        ),
    ];
    assert!(check(&source, None).is_ok());
}

#[test]
fn unrelated_ranks_do_not_rename_binders_in_exported_formulas() {
    let mut source = quantified_agreement();
    source.push(theorem(
        vec![("h", all("x", predicate_on("P", "x")))],
        all("y", predicate_on("Q", "y")),
        vec![],
        true,
    ));
    let before = &close_cases(&source, "target").unwrap()[0].goal;
    source.insert(1, decl("v0", DeclKind::Function(vec![], "A".into())));
    let after = &close_cases(&source, "target").unwrap()[0].goal;
    assert_eq!(before.hypotheses, after.hypotheses);
    assert_eq!(before.globals, after.globals);
    assert_eq!(before.goal, after.goal);
    assert!(!before.reserved.contains("v0") && after.reserved.contains("v0"));
}
