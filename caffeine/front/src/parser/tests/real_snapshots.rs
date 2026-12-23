use super::{named, parse};
use caffeine_kernel::syntax::{DeclKind, Expr, ProofKind};

#[test]
fn copied_closed_quotient_retains_its_text_and_elaborates_an_exact_value() {
    let source =
        "constant x: Real\nspec {\n    x = (1/5 / 3/10)\n    x = (-1.0 / 3.0)\n    show false\n}\n";
    let document = parse(source).unwrap();
    assert_eq!(document.snapshot.as_deref(), Some(source));
    let DeclKind::Theorem {
        requires, proof, ..
    } = &document.decls.last().unwrap().kind
    else {
        panic!("expected an open anonymous spec");
    };
    assert!(matches!(&proof.kind, ProofKind::Close { complete: false, lines } if lines.is_empty()));
    for ((_, formula), value) in requires.iter().zip(["$real.2/3", "$real.-1/3"]) {
        assert!(matches!(formula, Expr::Eq(_, right) if **right == named(value)));
        let literal = document
            .decls
            .iter()
            .find(|decl| decl.name == value)
            .unwrap();
        assert_eq!(literal.kind, DeclKind::Function(vec![], "Real".into()));
    }
    assert_eq!(requires.len(), 2);
}

#[test]
fn quotient_reentry_requires_two_real_literals_and_a_verified_anonymous_spec() {
    for term in [
        "(x / 3.0)",
        "(1.0 / x)",
        "(1.0 / 0.0)",
        "(1.0 / -3.0)",
        "(1 / 3.0)",
        "1.0 / 3.0",
        "(1.0 / (2.0 + 1.0))",
    ] {
        let source = format!("constant x: Real\nspec {{\n    x = {term}\n    show false\n}}\n");
        assert!(parse(&source).is_err(), "{term}");
    }
    for source in [
        "spec t { show (1.0 / 3.0) = 1/3 }\ntodo t\n",
        "spec {\n    1/3 = (1.0 / 3.0)\n    show false\n}\nproof t { close }\n",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
}
