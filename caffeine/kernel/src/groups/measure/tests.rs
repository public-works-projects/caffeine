use super::*;
use crate::syntax::Expr;

const POS: Pos = Pos { line: 1, column: 1 };

fn name(text: &str) -> Expr {
    Expr::Name(text.to_owned())
}

fn order(op: &str, a: &str, b: &str) -> Expr {
    Expr::App(op.into(), vec![name(a), name(b)])
}

fn either(a: Expr, b: Expr) -> Expr {
    Expr::Or(Box::new(a), Box::new(b))
}

fn not(a: Expr) -> Expr {
    Expr::Imp(Box::new(a), Box::new(Expr::False))
}

fn both(a: Expr, b: Expr) -> Expr {
    not(either(not(a), not(b)))
}

#[test]
fn prefix_lowers_to_exact_typed_terms_for_all_suffix_states() {
    let mut env = Env::default();
    for (id, kind) in [
        ("Int", DeclKind::Sort),
        ("$int.0", DeclKind::Function(vec![], "Int".into())),
        (
            "$int.le",
            DeclKind::Function(vec!["Int".into(); 2], "Bool".into()),
        ),
        (
            "$int.lt",
            DeclKind::Function(vec!["Int".into(); 2], "Bool".into()),
        ),
    ] {
        let decl = Decl {
            name: id.into(),
            sort_params: vec![],
            kind,
            pos: POS,
        };
        env.declare(&decl, |_| false).unwrap();
    }
    let locals = [("x".into(), "Int".into()), ("y".into(), "Int".into())].into();
    let lower = |expr: &Expr| env.lower(expr, &locals, POS).unwrap();
    let strong = both(order("$int.le", "$int.0", "x"), order("$int.lt", "y", "x"));
    let weak = order("$int.le", "y", "x");
    let tail = order("$int.lt", "x", "y");
    for (residue, expected) in [
        (Residual::Solved, weak.clone()),
        (Residual::Failed, strong.clone()),
        (
            Residual::Claim(lower(&tail)),
            either(strong, both(weak, tail)),
        ),
    ] {
        let Residual::Claim(emitted) = residue
            .prepend(&env, lower(&name("x")), lower(&name("y")), POS)
            .unwrap()
        else {
            panic!("integer prefix should emit a claim")
        };
        assert_eq!(emitted, lower(&expected));
    }
}
