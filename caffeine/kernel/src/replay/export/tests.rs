use super::*;
use crate::syntax::{Case, Constructor, Equation, Expr, Hint, Param, Pos};
use crate::{check, obligations};

const POS: Pos = Pos { line: 1, column: 1 };

fn param(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn decl(name: &str, kind: DeclKind) -> Decl {
    Decl {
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

fn auto() -> Proof {
    proof(ProofKind::Auto {
        start: 0,
        end: 4,
        hints: vec![Hint::Use("untrusted".into())],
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
    let [item]: [Obligation; 1] = obligations(decls, name).unwrap().try_into().unwrap();
    item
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
            proof(ProofKind::Refl),
        ),
        theorem(
            "query",
            vec![param("v0", "A")],
            vec![("h".into(), app("eqv", vec![named("v0")]))],
            app("eqv", vec![named("v0")]),
            auto(),
        ),
    ]
}

#[test]
fn target_stays_out_of_globals_and_checked_prefix_is_available() {
    let declarations = target_with_prior_facts();
    let ob = one(&declarations, "query");
    assert!(ob.auto);
    assert!(ob.case.is_none());
    assert_eq!(ob.theorem, "query");
    assert_eq!(ob.goal, equality(named("v0"), named("v1")));
    assert_eq!(ob.hypotheses["h"], ob.goal);
    assert_eq!(ob.globals["axiomEq"], equality(named("v1"), named("v1")));
    assert_eq!(ob.globals.len(), 2);
    for name in [
        "A", "Bool", "false", "v0", "v1", "eqv", "h", "axiomEq", "earlier",
    ] {
        assert!(ob.reserved.contains(name), "missing reserved name {name}");
    }
    assert_eq!(
        ob.globals["earlier"],
        Expr::Forall(
            param("v2", "A"),
            Box::new(equality(named("v2"), named("v2")))
        ),
    );
    assert!(ob.original.contains("h: eqv(v0)"));
    assert_eq!(ob.signatures["eqv"], (vec!["A".into()], "Bool".into()));
    assert!(check(&declarations, Some("earlier")).is_ok());
    assert!(
        check(&declarations, Some("query"))
            .unwrap_err()
            .message
            .contains("unresolved auto")
    );
}

#[test]
fn unresolved_prefix_and_invalid_target_requirements_are_rejected() {
    let earlier = theorem("early", vec![], vec![], Expr::False, auto());
    let target = theorem("target", vec![], vec![], Expr::False, auto());
    let err = obligations(&[earlier, target], "target").unwrap_err();
    assert!(err.message.contains("in 'early'") && err.message.contains("unresolved auto"));
    let target = theorem(
        "target",
        vec![],
        vec![("h".into(), named("future"))],
        Expr::False,
        auto(),
    );
    let err = obligations(&[target], "target").unwrap_err();
    assert!(err.message.contains("unknown term or function `future`"));
    let err = obligations(&[decl("A", DeclKind::Sort)], "A").unwrap_err();
    assert!(err.message.contains("is not a theorem"));
}

fn induction() -> Vec<Decl> {
    let leaf = Case {
        pos: POS,
        constructor: "Leaf".into(),
        fields: vec![],
        hypotheses: vec![],
        proof: proof(ProofKind::Apply("h".into(), vec![])),
    };
    let node = Case {
        pos: POS,
        constructor: "Node".into(),
        fields: vec!["child".into()],
        hypotheses: vec!["ih".into()],
        proof: auto(),
    };
    let target = theorem(
        "target",
        vec![param("tree", "Tree")],
        vec![("h".into(), app("p", vec![named("tree")]))],
        app("p", vec![named("tree")]),
        proof(ProofKind::Induction {
            var: "tree".into(),
            generalizing: vec!["h".into()],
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
    let [leaf, node]: [Obligation; 2] = obligations(&declarations, "target")
        .unwrap()
        .try_into()
        .unwrap();
    assert_eq!(leaf.case.as_deref(), Some("Leaf"));
    assert!(!leaf.auto);
    assert!(leaf.locals.is_empty());
    assert_eq!(leaf.goal, app("p", vec![named("Leaf")]));
    assert_eq!(
        leaf.hypotheses,
        BTreeMap::from([("h".into(), leaf.goal.clone())])
    );
    assert_eq!(node.case.as_deref(), Some("Node"));
    assert!(node.auto);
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
            .contains("case Node: unresolved auto")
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
        obligations(&declarations, "target").unwrap_err().message,
        check(&declarations, None).unwrap_err().message,
    );
    assert!(
        obligations(&declarations, "target")
            .unwrap_err()
            .message
            .contains("missing case 'Node'")
    );
    let mut declarations = induction();
    let DeclKind::Theorem { proof, .. } = &mut declarations.last_mut().unwrap().kind else {
        panic!("test fixture target")
    };
    let ProofKind::Induction { generalizing, .. } = &mut proof.kind else {
        panic!("test fixture induction")
    };
    generalizing.clear();
    assert_eq!(
        obligations(&declarations, "target").unwrap_err().message,
        check(&declarations, None).unwrap_err().message,
    );
    assert!(
        obligations(&declarations, "target")
            .unwrap_err()
            .message
            .contains("include it in 'generalizing'")
    );
}
