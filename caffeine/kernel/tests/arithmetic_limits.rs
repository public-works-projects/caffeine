use caffeine_kernel::syntax::{ArithmeticRule, ArithmeticStep, Decl, DeclKind, Expr, Param};
use caffeine_kernel::syntax::{Pos, Proof, ProofKind};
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

#[test]
fn repeated_references_to_a_large_int_atom_exhaust_checked_normalization() {
    // Lowering shares each Boolean guard between its two occurrences.
    // This compact input has hundreds of thousands of expanded nodes.
    let guard = (0..14).fold(Expr::False, |old, _| {
        Expr::App("$ite".into(), vec![old, Expr::False, Expr::False])
    });
    let x = Expr::Name("x".into());
    let large = Expr::App("opaque".into(), vec![guard]);
    let goal = equality(x.clone(), x.clone());
    let proof = Proof {
        pos: POS,
        kind: ProofKind::Close {
            uses: vec![],
            arithmetic: vec![ArithmeticStep {
                pos: POS,
                name: "claimed".into(),
                conclusion: goal.clone(),
                rule: ArithmeticRule::Lin(vec![("1".into(), "h".into()); 32_768]),
            }],
            complete: true,
        },
    };
    let source = [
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
                requires: vec![("h".into(), equality(large, x))],
                goal,
                proof,
            },
        ),
    ];
    let error = check_detailed(&source, Some("result")).unwrap_err();
    assert!(matches!(error, CheckFailure::Open(_)));
    let reason = "arithmetic certificate exceeds the checking budget";
    assert!(error.error().message.contains(reason), "{error:?}");
    let cases = close_cases(&source, "result").unwrap();
    assert!(cases[0].open.as_deref().unwrap().contains(reason));
    assert!(cases[0].effects.is_empty());
}
