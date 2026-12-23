use super::*;
use crate::syntax::{
    Case, Constructor, Decl, DeclKind, Equation, Expr, Param, Pos, Proof, ProofKind,
};
use crate::{CloseCase, check, close_cases};
use std::collections::BTreeMap;

const POS: Pos = Pos { line: 1, column: 1 };

fn param(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn decl(name: &str, kind: DeclKind) -> Decl {
    Decl {
        sort_params: Vec::new(),
        name: name.into(),
        kind,
        pos: POS,
    }
}

fn named(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn app(name: &str, args: Vec<Expr>) -> Expr {
    Expr::App(name.into(), args)
}

fn equality(left: Expr, right: Expr) -> Expr {
    Expr::Eq(Box::new(left), Box::new(right))
}

fn proof(kind: ProofKind) -> Proof {
    Proof { kind, pos: POS }
}

fn close(complete: bool) -> Proof {
    proof(ProofKind::Close {
        lines: vec![],
        complete,
    })
}

fn theorem(
    name: &str,
    params: Vec<Param>,
    requires: Vec<(String, Expr)>,
    goal: Expr,
    proof: Proof,
) -> Decl {
    decl(
        name,
        DeclKind::Theorem {
            params,
            requires,
            goal,
            proof,
        },
    )
}

fn one(decls: &[Decl], name: &str) -> Obligation {
    let [item]: [CloseCase; 1] = close_cases(decls, name).unwrap().try_into().unwrap();
    item.goal
}

fn target_with_prior_facts() -> [Decl; 6] {
    [
        decl("A", DeclKind::Sort),
        decl("v1", DeclKind::Function(vec![], "A".into())),
        decl(
            "eqv",
            DeclKind::Def(
                vec![param("x", "A")],
                "Bool".into(),
                vec![Equation {
                    pos: POS,
                    lhs: app("eqv", vec![named("x")]),
                    rhs: equality(named("x"), named("v1")),
                }],
            ),
        ),
        decl(
            "axiomEq",
            DeclKind::Axiom(vec![], app("eqv", vec![named("v1")])),
        ),
        theorem(
            "earlier",
            vec![param("x", "A")],
            vec![],
            equality(named("x"), named("x")),
            close(true),
        ),
        theorem(
            "query",
            vec![param("v0", "A")],
            vec![("h".into(), app("eqv", vec![named("v0")]))],
            app("eqv", vec![named("v0")]),
            close(false),
        ),
    ]
}

#[test]
fn target_stays_out_of_globals_and_checked_prefix_is_available() {
    let declarations = target_with_prior_facts();
    let ob = one(&declarations, "query");
    assert!(ob.case.is_none());
    assert_eq!(ob.theorem, "query");
    assert_eq!(ob.goal, app("eqv", vec![named("v0")]));
    assert_eq!(ob.hypotheses["h"], ob.goal);
    assert_eq!(ob.globals["axiomEq"], app("eqv", vec![named("v1")]));
    assert_eq!(ob.globals.len(), 3);
    assert_eq!(ob.definitions["eqv"], ["eqv_eq"]);
    for name in [
        "A", "Bool", "false", "v0", "v1", "eqv", "h", "axiomEq", "earlier",
    ] {
        assert!(ob.reserved.contains(name), "missing reserved name {name}");
    }
    assert_eq!(
        ob.globals["earlier"],
        Expr::Forall(
            param("v0", "A"),
            Box::new(equality(named("v0"), named("v0")))
        ),
    );
    assert!(ob.original.contains("h: eqv(v0)"));
    assert_eq!(ob.signatures["eqv"], (vec!["A".into()], "Bool".into()));
    assert!(check(&declarations, Some("earlier")).is_ok());
    assert!(
        check(&declarations, Some("query"))
            .unwrap_err()
            .message
            .contains("missing close")
    );
}

#[test]
fn unresolved_prefix_and_invalid_target_requirements_are_rejected() {
    let earlier = theorem("early", vec![], vec![], Expr::False, close(false));
    let target = theorem("target", vec![], vec![], Expr::False, close(false));
    let err = close_cases(&[earlier, target], "target").unwrap_err();
    assert!(err.message.contains("in 'early'") && err.message.contains("missing close"));
    let target = theorem(
        "target",
        vec![],
        vec![("h".into(), named("future"))],
        Expr::False,
        close(false),
    );
    let err = close_cases(&[target], "target").unwrap_err();
    assert!(err.message.contains("unknown term or function `future`"));
    let err = close_cases(&[decl("A", DeclKind::Sort)], "A").unwrap_err();
    assert!(err.message.contains("has no spec proof to inspect"));
}

fn induction() -> Vec<Decl> {
    let leaf = Case {
        pos: POS,
        constructor: "Leaf".into(),
        fields: vec![],
        hypotheses: vec![],
        proof: close(true),
    };
    let node = Case {
        pos: POS,
        constructor: "Node".into(),
        fields: vec!["child".into()],
        hypotheses: vec!["ih".into()],
        proof: close(false),
    };
    let target = theorem(
        "target",
        vec![param("tree", "Tree")],
        vec![("h".into(), app("p", vec![named("tree")]))],
        app("p", vec![named("tree")]),
        proof(ProofKind::Induction {
            close: false,
            var: "tree".into(),
            cases: vec![leaf, node],
        }),
    );
    vec![
        decl(
            "Tree",
            DeclKind::Data(vec![
                Constructor {
                    name: "Leaf".into(),
                    fields: vec![],
                },
                Constructor {
                    name: "Node".into(),
                    fields: vec!["Tree".into()],
                },
            ]),
        ),
        decl("p", DeclKind::Function(vec!["Tree".into()], "Bool".into())),
        target,
    ]
}

#[test]
fn induction_exports_each_cases_own_typed_context() {
    let declarations = induction();
    let [leaf, node]: [CloseCase; 2] = close_cases(&declarations, "target")
        .unwrap()
        .try_into()
        .unwrap();
    assert!(leaf.open.is_none());
    assert_eq!(node.open.as_deref(), Some("missing close"));
    let (leaf, node) = (leaf.goal, node.goal);
    assert_eq!(leaf.case.as_deref(), Some("Leaf"));
    assert!(leaf.locals.is_empty());
    assert_eq!(leaf.goal, app("p", vec![named("Leaf")]));
    assert_eq!(
        leaf.hypotheses,
        BTreeMap::from([("h".into(), leaf.goal.clone())])
    );
    assert_eq!(node.case.as_deref(), Some("Node"));
    assert_eq!(
        node.locals,
        BTreeMap::from([("child".into(), "Tree".into())])
    );
    assert_eq!(node.goal, app("p", vec![app("Node", vec![named("child")])]));
    let child = app("p", vec![named("child")]);
    assert_eq!(
        node.hypotheses["ih"],
        Expr::Imp(Box::new(child.clone()), Box::new(child))
    );
    assert_eq!(node.hypotheses["h"], node.goal);
    assert!(node.original.contains("child: Tree"));
    assert_eq!(
        node.signatures["Node"],
        (vec!["Tree".into()], "Tree".into())
    );
    assert!(
        check(&declarations, None)
            .unwrap_err()
            .message
            .contains("case Node: open goal: missing close")
    );
}

#[test]
fn export_and_independent_check_reject_the_same_bad_induction_skeleton() {
    let mut declarations = induction();
    let DeclKind::Theorem { proof, .. } = &mut declarations.last_mut().unwrap().kind else {
        panic!("test fixture target")
    };
    let ProofKind::Induction { cases, .. } = &mut proof.kind else {
        panic!("test fixture induction")
    };
    cases.pop();
    assert_eq!(
        close_cases(&declarations, "target").unwrap_err().message,
        check(&declarations, None).unwrap_err().message,
    );
    assert!(
        close_cases(&declarations, "target")
            .unwrap_err()
            .message
            .contains("missing case 'Node'")
    );
    let mut declarations = induction();
    let DeclKind::Theorem { proof, .. } = &mut declarations.last_mut().unwrap().kind else {
        panic!("test fixture target")
    };
    let ProofKind::Induction { cases, .. } = &mut proof.kind else {
        panic!("test fixture induction")
    };
    cases[0].proof = close(false);
    cases[1].fields.clear();
    assert_eq!(
        close_cases(&declarations, "target").unwrap_err().message,
        check(&declarations, None).unwrap_err().message,
    );
    assert!(
        close_cases(&declarations, "target")
            .unwrap_err()
            .message
            .contains("expected 1 fields, found 0")
    );
}
