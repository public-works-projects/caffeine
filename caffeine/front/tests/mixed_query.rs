//! R-ARITH-08. Compare explicit source conversions with their native query ranks.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, session::run_with_solver};
use caffeine_kernel::syntax::{DeclKind, Expr, Pos};
use serde_json::Value;

fn inspect(source: &str) -> Result<Value, String> {
    let reply = run_with_solver(source, false, |_| {
        panic!("Offline inspection reached the worker")
    })?;
    Ok(reply["cases"][0].clone())
}

const EXPLICIT: &str = "spec conversion(n: Int, x: Real) {
    floor: toReal(n) <= x
    real: isInt(x)
    show floorToInt(x) = n
}
proof conversion { close }
";

#[test]
fn the_parser_declares_exact_ranks_and_keeps_fact_labels() {
    let doc = parse(EXPLICIT).unwrap();
    for (head, input, output) in [
        ("$mixed.real", "Int", "Real"),
        ("$mixed.floor", "Real", "Int"),
        ("$mixed.is_integer", "Real", "Bool"),
    ] {
        let declaration = doc.decls.iter().find(|decl| decl.name == head).unwrap();
        assert_eq!(declaration.pos, Pos::default());
        assert_eq!(
            declaration.kind,
            DeclKind::Function(vec![input.into()], output.into())
        );
        assert!(declaration.sort_params.is_empty());
    }
    let DeclKind::Theorem { requires, goal, .. } = &doc.decls.last().unwrap().kind else {
        panic!("expected source spec");
    };
    assert_eq!(requires[0].0, "floor");
    assert_eq!(requires[1].0, "real");
    assert!(matches!(&requires[1].1, Expr::App(head, args)
        if head == "$mixed.is_integer" && args == &[Expr::Name("x".into())]));
    assert!(
        matches!(goal, Expr::Eq(lhs, _) if matches!(lhs.as_ref(), Expr::App(head, _)
        if head == "$mixed.floor"))
    );
    assert!(doc.contextual_keyword(EXPLICIT.find("toReal(n)").unwrap()));
    assert!(!doc.contextual_keyword(EXPLICIT.find("floor:").unwrap()));
}

#[test]
fn the_query_exports_native_conversions_and_displays_source_calls() {
    let page = inspect(EXPLICIT).unwrap();
    let smt = page["smt"].as_str().unwrap();
    for assertion in [
        "(assert (<= (to_real n) x))",
        "(assert (is_int x))",
        "(assert (not (= (to_int x) n)))",
    ] {
        assert!(smt.contains(assertion), "{assertion}\n{smt}");
    }
    assert!(!smt.contains("$mixed."));
    for call in ["toReal(n)", "isInt(x)", "floorToInt(x)"] {
        assert!(page["query"].as_str().unwrap().contains(call), "{page}");
    }
}

#[test]
fn ordinary_smt_conversion_names_are_aliased_as_user_terms() {
    let source = "function to_real(Int) -> Real
function to_int(Real) -> Int
predicate is_int(Real)
spec example(n: Int, x: Real) {
    is_int(to_real(n))
    isInt(toReal(n))
    show to_int(x) = floorToInt(x)
}
proof example { close }
";
    let page = inspect(source).unwrap();
    let smt = page["smt"].as_str().unwrap();
    assert!(
        smt.contains("(assert ($caffeine.user.is_int ($caffeine.user.to_real n)))"),
        "{smt}"
    );
    assert!(smt.contains("(assert (is_int (to_real n)))"), "{smt}");
    assert!(
        smt.contains("(assert (not (= ($caffeine.user.to_int x) (to_int x))))"),
        "{smt}"
    );
    assert!(
        page["query"]
            .as_str()
            .unwrap()
            .contains("to_int(x) = floorToInt(x)"),
        "{page}"
    );
}

#[test]
fn former_conversion_names_are_ordinary_user_terms() {
    let source = "function real(Int) -> Real
function floor(Real) -> Int
predicate is_integer(Real)
spec example(n: Int, x: Real) {
    is_integer(real(n))
    isInt(toReal(n))
    show floor(x) = floorToInt(x)
}
proof example { close }
";
    let doc = parse(source).unwrap();
    assert!(!doc.contextual_keyword(source.find("real(n)").unwrap()));
    assert!(doc.contextual_keyword(source.find("toReal(n)").unwrap()));
    let page = inspect(source).unwrap();
    let smt = page["smt"].as_str().unwrap();
    for assertion in [
        "(assert (is_integer (real n)))",
        "(assert (is_int (to_real n)))",
        "(assert (not (= (floor x) (to_int x))))",
    ] {
        assert!(smt.contains(assertion), "{assertion}\n{smt}");
    }
}

#[test]
fn declarations_and_binders_cannot_replace_a_conversion() {
    for source in [
        "function toReal(Int) -> Real",
        "constant floorToInt: Int",
        "data D = isInt",
        "spec toReal() { true }\ntodo toReal",
        "spec t(toReal: Int) { true }\ntodo t",
        "spec t() { forall floorToInt: Int. true }\ntodo t",
    ] {
        let error = parse(source).expect_err("reserved conversion identifier");
        assert!(error.message.contains("built-in conversion"), "{error:?}");
    }
    for expression in ["toReal", "toReal()", "floorToInt(x, x)", "isInt[Real](x)"] {
        let source = format!("spec t(x: Real) {{ {expression} = x }}\ntodo t");
        assert!(parse(&source).is_err(), "{source}");
    }
}

#[test]
fn conversions_in_triggers_use_the_checked_native_rank() {
    let source = "predicate Seen(Int)
spec offered(x: Real) {
    Seen(floorToInt(x))
    trigger Seen(floorToInt(x))
}
postulate offered
spec example(x: Real) { Seen(floorToInt(x)) }
proof example {
    allow offered
    close
}
";
    let page = inspect(source).unwrap();
    let smt = page["smt"].as_str().unwrap();
    assert!(smt.contains(":pattern ((Seen (to_int x"), "{smt}");
    assert!(!smt.contains("$mixed."), "{smt}");
}

#[test]
fn conversions_are_strictly_sorted_and_never_inserted_implicitly() {
    for formula in [
        "toReal(x) = x",
        "floorToInt(n) = n",
        "isInt(n)",
        "n < x",
        "x = n",
    ] {
        let source = format!("spec t(n: Int, x: Real) {{ {formula} }}\nproof t {{ close }}");
        parse(&source).expect("the kernel checks conversion and comparison sorts");
        let error = inspect(&source).unwrap_err();
        assert!(error.contains("sort"), "{formula}\n{error}");
    }
}
