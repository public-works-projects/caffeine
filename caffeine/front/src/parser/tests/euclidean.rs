use super::{app, named, parse};
use caffeine_kernel::syntax::{
    ArithmeticRule, DeclKind, DivisionLaw, Expr, Pos, ProofKind, ProofLine,
};

fn operand(source: &str) -> Expr {
    let doc = parse(&format!("spec test(x: Int) {{ {source} = 0 }}\ntodo test")).unwrap();
    let DeclKind::Theorem {
        goal: Expr::Eq(lhs, _),
        ..
    } = &doc.decls.last().unwrap().kind
    else {
        panic!("expected equality");
    };
    *lhs.clone()
}

#[test]
fn euclidean_calls_keep_their_argument_trees() {
    let div = |left, right| app("$int.div", vec![left, right]);
    let rem = |left, right| app("$int.mod", vec![left, right]);
    let times = |left, right| app("$scalar.mul", vec![left, right]);
    let add = |left, right| app("$scalar.add", vec![left, right]);
    assert_eq!(
        operand("divEuclid(-17, -5)"),
        div(named("$int.-17"), named("$int.-5"))
    );
    assert_eq!(
        operand("remEuclid(-x, 5)"),
        rem(app("$scalar.neg", vec![named("x")]), named("$int.5"))
    );
    assert_eq!(
        operand("divEuclid(x * 2, 4)"),
        div(times(named("x"), named("$int.2")), named("$int.4"))
    );
    assert_eq!(
        operand("x + remEuclid(divEuclid(8, 4), 3) * 2"),
        add(
            named("x"),
            times(
                rem(div(named("$int.8"), named("$int.4")), named("$int.3")),
                named("$int.2")
            )
        )
    );
}

#[test]
fn all_division_ranks_stay_integer_alongside_shared_real_arithmetic() {
    let source = "predicate combination(Int, Int, Int, Int, Int, Int, Real)
spec test(a: Int, b: Int, x: Real) {
    combination(divEuclid(a, b), remEuclid(a, b), divTrunc(a, b),
        remTrunc(a, b), divFloor(a, b), modFloor(a, b), x + 1.0)
}
todo test";
    let doc = parse(source).unwrap();
    let rank = |sort: &str| DeclKind::Function(vec![sort.into(), sort.into()], sort.into());
    for name in [
        "$int.div",
        "$int.mod",
        "$int.divTrunc",
        "$int.remTrunc",
        "$int.divFloor",
        "$int.modFloor",
    ] {
        let decl = doc.decls.iter().find(|decl| decl.name == name).unwrap();
        assert_eq!(decl.kind, rank("Int"), "{name}");
    }
    let add = doc
        .decls
        .iter()
        .find(|decl| decl.name == "$real.add")
        .unwrap();
    assert_eq!(add.kind, rank("Real"));
    assert_eq!(
        doc.decls
            .iter()
            .filter(|d| d.name.starts_with("$real.")
                && matches!(&d.kind, DeclKind::Function(inputs, _) if !inputs.is_empty()))
            .count(),
        1
    );
}

#[test]
fn native_names_are_ordinary_source_names() {
    let source = "// division ℤ
function div(Int, Int) -> Int
spec example(mod: Int) { div(mod, 3) = divEuclid(mod, 3) or remEuclid(mod, 3) = mod }
todo example
";
    let doc = parse(source).unwrap();
    let rank = DeclKind::Function(vec!["Int".into(), "Int".into()], "Int".into());
    for name in ["div", "$int.div", "$int.mod"] {
        let decl = doc.decls.iter().find(|decl| decl.name == name).unwrap();
        assert_eq!(decl.kind, rank);
    }
    let DeclKind::Theorem {
        goal: Expr::Or(equality, remainder),
        ..
    } = &doc.decls.last().unwrap().kind
    else {
        panic!("expected disjunction");
    };
    let args = vec![named("mod"), named("$int.3")];
    assert_eq!(
        **equality,
        Expr::Eq(
            Box::new(app("div", args.clone())),
            Box::new(app("$int.div", args.clone()))
        )
    );
    assert_eq!(
        **remainder,
        Expr::Eq(Box::new(app("$int.mod", args)), Box::new(named("mod")))
    );
    for form in ["div(Int", "mod: Int", "div(mod", "mod, 3"] {
        assert!(!doc.contextual_keyword(source.find(form).unwrap()));
    }
}

#[test]
fn euclidean_working_records_each_selector_and_the_order_of_signed_witnesses() {
    let source = "spec t(n: Int) { true }
proof t {
    arith parts: n = (divEuclid(n, -5)) * -5 + remEuclid(n, -5) by euclid identity(n, -5)
    arith lo: 0 <= remEuclid(n, -5) by euclid lower(n, -5)
    arith hi: remEuclid(n, -5) < 5 by euclid upper(n, -5)
    arith q: divEuclid(-17, 5) = -4 by euclid quotient(-17, 5, -4, +003)
    arith r: remEuclid(-17, -5) = 3 by euclid remainder(-17, -5, +04, 3)
    close
}
";
    let doc = parse(source).unwrap();
    let DeclKind::Theorem { proof, .. } = &doc.decls.last().unwrap().kind else {
        panic!("expected theorem");
    };
    let ProofKind::Close {
        lines,
        complete: true,
    } = &proof.kind
    else {
        panic!("expected a complete proof");
    };
    use DivisionLaw::*;
    let expected = [
        (Identity, "n", "$int.-5"),
        (Lower, "n", "$int.-5"),
        (Upper, "n", "$int.-5"),
        (Quotient("-4".into(), "003".into()), "$int.-17", "$int.5"),
        (Remainder("04".into(), "3".into()), "$int.-17", "$int.-5"),
    ];
    assert_eq!(lines.len(), expected.len());
    for (line, (law, dividend, divisor)) in lines.iter().zip(expected) {
        let ProofLine::Arithmetic(step) = line else {
            panic!("expected arithmetic")
        };
        let ArithmeticRule::Division(working) = &step.rule else {
            panic!("expected Euclidean working")
        };
        assert_eq!(working.law, law);
        assert_eq!(working.guard, None);
        assert_eq!(working.dividend, named(dividend));
        assert_eq!(working.divisor, named(divisor));
        assert!(!step.references_goal());
    }
}

#[test]
fn euclidean_working_tracks_its_entire_multiline_byte_span() {
    let line = "arith parts: n = (divEuclid(n, -5))*-5 + remEuclid(n, -5) by euclid identity(\r\n        n, -5\r\n    )";
    let source = format!(
        "// ℤ\r\nspec t(n: Int) {{ true }}\r\nproof t {{\r\n    {line} // keep\r\n    close\r\n}}\r\n"
    );
    let doc = parse(&source).unwrap();
    let span = doc.step_span("t", &[], 0).unwrap();
    assert_eq!(span.start, source.find("arith parts").unwrap());
    assert_eq!(&source[span], line);
    let DeclKind::Theorem { proof, .. } = &doc.decls.last().unwrap().kind else {
        panic!("expected theorem");
    };
    let ProofKind::Close { lines, .. } = &proof.kind else {
        panic!("expected direct proof")
    };
    let [ProofLine::Arithmetic(step)] = lines.as_slice() else {
        panic!("expected arithmetic")
    };
    assert_eq!(step.pos, Pos { line: 4, column: 5 });
}

#[test]
fn malformed_certificates_are_rejected_by_the_reader() {
    for working in [
        "unknown(17,5)",
        "identity 17,5",
        "identity(17)",
        "lower(17,5,0)",
        "upper(17 5)",
        "quotient(17,5,3)",
        "remainder(17,5,3,2,1)",
        "quotient(17,5,x,2)",
        "remainder(17,5,3,-)",
        "identity(17,5) from",
        "lower(17,5) from @0",
        "lower(17,5)\n    from evidence",
    ] {
        let source = format!(
            "spec t {{ true }}\nproof t {{\n    arith a: true by euclid {working}\n    close\n}}\n"
        );
        assert!(parse(&source).is_err(), "{working}");
    }
    for term in ["17 div", "17 rem 5", "17 mod * 5"] {
        assert!(
            parse(&format!("spec t {{ {term} = 2 }}\ntodo t\n")).is_err(),
            "{term}"
        );
    }
}
