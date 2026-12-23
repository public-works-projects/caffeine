use super::{app, named, parse};
use caffeine_kernel::syntax::{DeclKind, Expr, ProofKind};

#[test]
fn copied_real_quotients_keep_their_explicit_argument_trees() {
    let source = "constant x: Real\nspec {\n    x = divReal(-1.0, 3.0)\n    x = divReal(x, 0.0)\n    show false\n}\n";
    let document = parse(source).unwrap();
    assert_eq!(document.snapshot.as_deref(), Some(source));
    let DeclKind::Theorem {
        requires, proof, ..
    } = &document.decls.last().unwrap().kind
    else {
        panic!("expected an open anonymous spec");
    };
    assert!(matches!(&proof.kind, ProofKind::Close { complete: false, lines } if lines.is_empty()));
    assert_eq!(requires.len(), 2);
    for ((_, formula), operands) in requires
        .iter()
        .zip([["$real.-1/1", "$real.3/1"], ["x", "$real.0/1"]])
    {
        let expected = app("$real.div", operands.into_iter().map(named).collect());
        assert!(matches!(formula, Expr::Eq(_, right) if **right == expected));
    }
}

#[test]
fn every_retired_slash_is_reported_at_the_slash() {
    for term in [
        "(x / 3.0)",
        "(1.0 / x)",
        "(1.0 / 0.0)",
        "(1.0 / -3.0)",
        "(1 / 3.0)",
        "1.0 / 3.0",
        "(1.0 / (2.0 + 1.0))",
        "-1/3",
    ] {
        let source = format!("constant x: Real\nspec {{\n    x = {term}\n    show false\n}}\n");
        let error = parse(&source).unwrap_err();
        assert!(error.message.contains("divReal"), "{term}: {error:?}");
        assert_eq!(error.pos.line, 3);
        assert_eq!(error.pos.column, 9 + term.find('/').unwrap());
    }
    for source in [
        "spec t { show 1/3 = 0.0 }\ntodo t",
        "spec t { show true }\nproof t { arith row: true by lin 1/3 h }",
    ] {
        assert!(parse(source).unwrap_err().message.contains("divReal"));
    }
}
