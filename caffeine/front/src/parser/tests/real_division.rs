use super::{app, named, parse};
use crate::parser::Document;
use caffeine_kernel::syntax::{ArithmeticRule, DeclKind, Expr, Pos, ProofKind, ProofLine};

#[test]
fn real_division_retains_symbolic_nested_literal_and_zero_operands() {
    let document =
        parse("spec t(x: Real) { show divReal(x, divReal(-1.0, 3.0)) = divReal(x, 0.0) }\ntodo t")
            .unwrap();
    let division = document
        .decls
        .iter()
        .find(|d| d.name == "$real.div")
        .unwrap();
    assert_eq!(division.pos, Pos::default());
    assert_eq!(
        division.kind,
        DeclKind::Function(vec!["Real".into(), "Real".into()], "Real".into())
    );
    assert!(!document.decls.iter().any(|d| d.name == "Int"));
    let DeclKind::Theorem {
        goal: Expr::Eq(left, right),
        ..
    } = &document.decls.last().unwrap().kind
    else {
        panic!("expected an equality");
    };
    let literal = app("$real.div", vec![named("$real.-1/1"), named("$real.3/1")]);
    assert_eq!(**left, app("$real.div", vec![named("x"), literal]));
    assert_eq!(
        **right,
        app("$real.div", vec![named("x"), named("$real.0/1")])
    );
}

#[test]
fn real_division_reserves_its_name_and_requires_two_arguments() {
    for input in [
        "divReal",
        "divReal()",
        "divReal(x)",
        "divReal(x, x, x)",
        "divReal[Real](x, x)",
    ] {
        let source = format!("spec t(x: Real) {{ show {input} = x }}\ntodo t");
        assert!(parse(&source).is_err(), "{source}");
    }
    for source in [
        "function divReal(Real, Real) -> Real",
        "data T = divReal",
        "spec t(divReal: Real) { show true }\ntodo t",
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains("divReal"), "{error:?}");
    }
}

#[test]
fn a_trigger_only_quotient_has_a_declared_rank_and_keeps_its_operands() {
    let source = "predicate Seen(Real)
spec offered(x: Real) {
    Seen(x)
    trigger Seen(divReal(x, 3.0))
}
postulate offered
";
    let doc = parse(source).unwrap();
    let quotient = app("$real.div", vec![named("x"), named("$real.3/1")]);
    assert_eq!(doc.triggers["offered"], [vec![app("Seen", vec![quotient])]]);
    assert!(doc.decls.iter().any(|decl| decl.name == "$real.div"));
}

#[test]
fn split_quotient_weights_reduce_signed_values_and_complete_at_zero() {
    let document =
        weight("split(n, 0) left divReal(2.0, -3.0) @guard right divReal(-8.0, -0.0) @guard")
            .unwrap();
    let DeclKind::Theorem { proof, .. } = &document.decls.last().unwrap().kind else {
        panic!("expected a spec");
    };
    let ProofKind::Close { lines, .. } = &proof.kind else {
        panic!("expected a proof");
    };
    let [ProofLine::Arithmetic(row)] = lines.as_slice() else {
        panic!("expected one arithmetic line");
    };
    let ArithmeticRule::Split(split) = &row.rule else {
        panic!("expected split weights");
    };
    assert_eq!(split.left, [("-2/3".into(), "@guard".into())]);
    assert_eq!(split.right, [("0/1".into(), "@guard".into())]);
    assert!(!document.decls.iter().any(|decl| decl.name == "Real"));
}

#[test]
fn certificate_quotients_require_two_literal_real_operands() {
    for value in [
        "divReal(1, 3.0)",
        "divReal(1.0, 3)",
        "divReal(1.0, x)",
        "divReal(1.0 + 2.0, 3.0)",
        "divReal(1.0, divReal(1.0, 3.0))",
        "divReal(1.0, 2.0, 3.0)",
        "divReal(1.0)",
    ] {
        assert!(weight(&format!("lin {value} h")).is_err(), "{value}");
    }
}

fn weight(rule: &str) -> Result<Document, caffeine_kernel::syntax::Error> {
    parse(&format!(
        "spec t(n: Int) {{ show true }}\nproof t {{\n    arith row: true by {rule}\n}}"
    ))
}
