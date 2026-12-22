use caffeine_kernel::syntax::{ArithmeticRule, ArithmeticStep, Decl, DeclKind, Expr, Param};
use caffeine_kernel::syntax::{Pos, Proof, ProofKind, ProofLine};
use caffeine_kernel::{CheckFailure, check_detailed, close_cases};

const POS: Pos = Pos { line: 4, column: 1 };

fn declaration(name: &str, kind: DeclKind) -> Decl {
    Decl {
        name: name.into(),
        kind,
        pos: POS,
    }
}

fn equality(left: Expr, right: Expr) -> Expr {
    Expr::Eq(Box::new(left), Box::new(right))
}

fn linear_proof(guard_depth: usize, references: usize) -> [Decl; 3] {
    let guard = (0..guard_depth).fold(Expr::False, |old, _| {
        Expr::App("$ite".into(), vec![old, Expr::False, Expr::False])
    });
    let x = Expr::Name("x".into());
    let large = Expr::App("opaque".into(), vec![guard]);
    let goal = equality(x.clone(), x.clone());
    let premise = equality(large, x);
    // An odd list of alternating weights derives exactly the original equality.
    let rows = (0..references)
        .map(|index| {
            let weight = if index % 2 == 0 { "1" } else { "-1" };
            (weight.into(), "h".into())
        })
        .collect();
    let proof = Proof {
        pos: POS,
        kind: ProofKind::Close {
            lines: vec![ProofLine::Arithmetic(ArithmeticStep {
                pos: POS,
                name: "claimed".into(),
                conclusion: premise.clone(),
                rule: ArithmeticRule::Lin(rows),
            })],
            complete: true,
        },
    };
    [
        declaration("Int", DeclKind::Sort),
        declaration(
            "opaque",
            DeclKind::Function(vec!["Bool".into()], "Int".into()),
        ),
        declaration(
            "result",
            DeclKind::Theorem {
                params: vec![Param {
                    name: "x".into(),
                    sort: "Int".into(),
                }],
                requires: vec![("h".into(), premise)],
                goal,
                proof,
            },
        ),
    ]
}

fn assert_budget_exhausted(source: &[Decl]) {
    let error = check_detailed(source, Some("result")).unwrap_err();
    assert!(matches!(error, CheckFailure::Open(_)));
    let reason = "arithmetic certificate exceeds the checking budget";
    assert!(error.error().message.contains(reason), "{error:?}");
    let cases = close_cases(source, "result").unwrap();
    assert!(cases[0].open.as_deref().unwrap().contains(reason));
    assert!(cases[0].effects.is_empty());
}

#[test]
fn repeated_references_to_an_admissible_atom_exhaust_cumulative_normalization() {
    const REFERENCES: usize = 4_095;
    const GUARD_DEPTH: usize = 5;
    for source in [linear_proof(GUARD_DEPTH, 1), linear_proof(0, REFERENCES)] {
        check_detailed(&source, Some("result")).unwrap();
        let cases = close_cases(&source, "result").unwrap();
        assert!(cases[0].open.is_none());
        assert_eq!(cases[0].effects.len(), 1);
    }
    assert_budget_exhausted(&linear_proof(GUARD_DEPTH, REFERENCES));
}

#[test]
fn oversized_shared_guard_exhausts_the_atom_limit() {
    // Each conditional shares its guard between two children in the lowered term.
    // Keep a long reference list to exercise the absence of an eager full traversal
    // per reference before normalization rejects the oversized atom.
    assert_budget_exhausted(&linear_proof(14, 32_767));
}
