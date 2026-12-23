use super::*;
use crate::syntax::{Equation, Expr, Param, Pos, Proof, ProofKind, Use};
use crate::{check, close_cases};

const POS: Pos = Pos { line: 1, column: 1 };

fn declaration(name: &str, kind: DeclKind) -> Decl {
    Decl {
        sort_params: Vec::new(),
        name: name.into(),
        pos: POS,
        kind,
    }
}

fn param(name: &str) -> Param {
    Param {
        name: name.into(),
        sort: "A".into(),
    }
}

fn local(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn application(symbol: &str, arg: &str) -> Expr {
    Expr::App(symbol.into(), vec![local(arg)])
}

fn definition(name: &str, rhs: Expr) -> Decl {
    declaration(
        name,
        DeclKind::Def(
            vec![param("x")],
            "A".into(),
            vec![Equation {
                pos: POS,
                lhs: application(name, "x"),
                rhs,
            }],
        ),
    )
}

#[test]
fn declaration_runs_break_on_kind_boundaries() {
    let declarations = [
        declaration("A", DeclKind::Data(vec![])),
        declaration("B", DeclKind::Data(vec![])),
        definition("f", local("x")),
        definition("g", local("x")),
        declaration("C", DeclKind::Data(vec![])),
        declaration("D", DeclKind::Sort),
        declaration("E", DeclKind::Sort),
    ];
    let lengths: Vec<_> = declaration_groups(&declarations)
        .map(<[Decl]>::len)
        .collect();
    assert_eq!(lengths, [2, 2, 1, 1, 1]);
}

#[test]
fn a_definition_group_publishes_clauses_with_their_respective_owners() {
    let proof = Proof {
        pos: POS,
        kind: ProofKind::Close {
            lines: ["f_eq", "g_eq"]
                .into_iter()
                .map(|name| Use {
                    pos: POS,
                    name: name.into(),
                    args: vec![local("a")],
                    witnesses: Vec::new(),
                })
                .map(crate::syntax::ProofLine::Use)
                .collect(),
            complete: true,
        },
    };
    let declarations = [
        declaration("A", DeclKind::Sort),
        definition("f", application("g", "x")),
        definition("g", local("x")),
        declaration(
            "identity",
            DeclKind::Theorem {
                params: vec![param("a")],
                requires: Vec::new(),
                goal: Expr::Eq(Box::new(application("f", "a")), Box::new(local("a"))),
                proof,
            },
        ),
    ];
    let cases = close_cases(&declarations, "identity").unwrap();
    assert!(cases[0].open.is_none());
    assert_eq!(cases[0].goal.definitions["f"], ["f_eq"]);
    assert_eq!(cases[0].goal.definitions["g"], ["g_eq"]);
    assert_eq!(
        check(&declarations, Some("identity")).unwrap()[0].direct,
        ["f_eq", "g_eq"]
    );
}
