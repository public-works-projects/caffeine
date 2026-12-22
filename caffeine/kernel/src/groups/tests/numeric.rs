//! Typed boundary controls independent of the source parser and worker.
use super::*;
use crate::syntax::{Level, ProofLine};
use crate::{CheckFailure, check_detailed, termination::decreases};

fn integer(name: &str) -> Level {
    Level::Integer(n(name))
}

fn int_theory() -> Vec<Decl> {
    let order = |name| {
        decl(
            name,
            DeclKind::Function(vec!["Int".into(); 2], "Bool".into()),
        )
    };
    vec![
        decl("Int", DeclKind::Sort),
        decl("$int.0", DeclKind::Function(vec![], "Int".into())),
        order("$int.lt"),
        order("$int.le"),
    ]
}

fn with_levels(levels: Vec<Level>, body: Proof) -> Proof {
    proof(ProofKind::Measured {
        measure: Measure { levels, rank: 0 },
        proof: Box::new(body),
    })
}

fn recursion(levels: Vec<Level>, recursive: bool) -> Decl {
    let calls = if recursive {
        vec![use_("f", vec![n("x")])]
    } else {
        vec![]
    };
    theorem(
        "f",
        vec![param("x", "Int")],
        implies(Expr::False, Expr::False),
        with_levels(levels, close(calls)),
    )
}

#[test]
fn no_untyped_or_unbound_score_even_without_calls() {
    let mut decls = int_theory();
    decls.push(decl(
        "hide",
        DeclKind::Function(vec!["Bool".into()], "Int".into()),
    ));
    let quantified = Expr::Forall(param("y", "Int"), Box::new(Expr::False));
    for level in [
        integer("missing"),
        Level::Integer(Expr::False),
        Level::Param(0),
        Level::Integer(app("hide", vec![quantified])),
    ] {
        for recursive in [true, false] {
            decls.push(recursion(vec![level.clone()], recursive));
            assert!(matches!(
                check_detailed(&decls, None),
                Err(CheckFailure::Rejected(_))
            ));
            assert!(close_cases(&decls, "f").is_err());
            decls.pop();
        }
    }
}

#[test]
fn neither_numeric_identity_nor_a_malformed_rank_can_discharge_a_call() {
    let mut decls = int_theory();
    decls.push(recursion(vec![integer("x")], true));
    assert!(matches!(
        check_detailed(&decls, None),
        Err(CheckFailure::Open(_))
    ));
    let exported = close_cases(&decls, "f").unwrap().remove(0);
    assert!(exported.goal.instances.is_empty());
    assert_eq!(exported.decrease.unwrap().1, "0 <= x and x < x");
    decls[2].kind = DeclKind::Function(vec!["Int".into(); 2], "Int".into());
    assert!(check(&decls, None).unwrap_err().message.contains("rank"));
    decls.remove(2);
    assert!(check(&decls, None).unwrap_err().message.contains("$int.lt"));
}

#[test]
fn a_structural_head_cannot_mask_an_invalid_suffix() {
    let mut decls = int_theory();
    decls.push(peano());
    let params = vec![param("n", "Nat"), param("x", "Int")];
    let member = |name, peer, suffix| {
        let body = proof(ProofKind::Match {
            close: false,
            var: "n".into(),
            cases: vec![
                case("Z", &[], vec![]),
                case("S", &["k"], vec![use_(peer, vec![n("k"), n("x")])]),
            ],
        });
        theorem(
            name,
            params.clone(),
            implies(Expr::False, Expr::False),
            with_levels(vec![Level::Param(0), suffix], body),
        )
    };
    decls.push(member("f", "g", integer("x")));
    decls.push(member("g", "f", integer("x")));
    assert!(check(&decls, None).is_ok());
    *decls.last_mut().unwrap() = member("g", "f", Level::Param(0));
    assert!(
        check(&decls, None)
            .unwrap_err()
            .message
            .contains("incompatible")
    );
    *decls.last_mut().unwrap() = member("g", "f", integer("k"));
    assert!(check(&decls, None).unwrap_err().message.contains("unknown"));
    let measure = Measure {
        levels: vec![Level::Param(0), integer("x")],
        rank: 0,
    };
    assert!(!decreases(&measure, &measure, &[vec![Smaller]]));
}

#[test]
fn a_numeric_prefix_with_a_structural_drop_still_needs_a_closed_weak_row() {
    let mut decls = int_theory();
    decls.push(peano());
    let member = |include: bool| {
        let weak = app("$int.le", vec![n("x"), n("x")]);
        let mut step = case("S", &["k"], vec![use_("f", vec![n("k"), n("x")])]);
        if include && let ProofKind::Close { lines, .. } = &mut step.proof.kind {
            lines.insert(
                0,
                ProofLine::Check {
                    pos: POS,
                    statement: weak.clone(),
                },
            );
        }
        let body = proof(ProofKind::Match {
            close: false,
            var: "n".into(),
            cases: vec![case("Z", &[], vec![]), step],
        });
        let mut d = theorem(
            "f",
            vec![param("n", "Nat"), param("x", "Int")],
            implies(Expr::False, Expr::False),
            with_levels(vec![integer("x"), Level::Param(0)], body),
        );
        if let DeclKind::Theorem { requires, .. } = &mut d.kind {
            requires.push(("bound".into(), weak));
        }
        d
    };
    decls.push(member(false));
    let export = close_cases(&decls, "f").unwrap().remove(1);
    assert_eq!(export.decrease.unwrap().1, "x <= x");
    assert!(check(&decls, None).is_err());
    *decls.last_mut().unwrap() = member(true);
    assert!(check(&decls, None).is_ok());
}
