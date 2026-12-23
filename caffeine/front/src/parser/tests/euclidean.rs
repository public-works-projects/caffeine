use super::{app, named, parse};
use caffeine_kernel::syntax::{
    ArithmeticRule, DeclKind, EuclideanLaw, Expr, Pos, ProofKind, ProofLine,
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
fn division_and_remainder_share_left_associative_multiplication_precedence() {
    let div = |left, right| app("$int.div", vec![left, right]);
    let rem = |left, right| app("$int.mod", vec![left, right]);
    let times = |left, right| app("$int.mul", vec![left, right]);
    let add = |left, right| app("$int.add", vec![left, right]);
    assert_eq!(
        operand("-17 div -5"),
        div(named("$int.-17"), named("$int.-5"))
    );
    assert_eq!(
        operand("-x mod 5"),
        rem(times(named("$int.-1"), named("x")), named("$int.5"))
    );
    assert_eq!(
        operand("x * 2 div 4"),
        div(times(named("x"), named("$int.2")), named("$int.4"))
    );
    assert_eq!(
        operand("x + 8 div 4 mod 3 * 2"),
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
fn infix_tokens_are_contextual_and_leave_ordinary_names_available() {
    let source = "// division ℤ
function div(Int, Int) -> Int
spec example(mod: Int) { div(mod, 3) = mod div 3 or mod mod 3 = mod }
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
    for form in ["mod div 3", "mod mod 3"] {
        let lhs = source.find(form).unwrap();
        assert!(!doc.contextual_keyword(lhs));
        assert!(doc.contextual_keyword(lhs + "mod ".len()));
    }
    for form in ["div(Int", "mod: Int", "div(mod", "mod, 3"] {
        assert!(!doc.contextual_keyword(source.find(form).unwrap()));
    }
}

#[test]
fn euclidean_working_records_each_selector_and_the_order_of_signed_witnesses() {
    let source = "spec t(n: Int) { true }
proof t {
    arith parts: n = (n div -5) * -5 + n mod -5 by euclid identity(n, -5)
    arith lo: 0 <= n mod -5 by euclid lower(n, -5)
    arith hi: n mod -5 < 5 by euclid upper(n, -5)
    arith q: -17 div 5 = -4 by euclid quotient(-17, 5, -4, +003)
    arith r: -17 mod -5 = 3 by euclid remainder(-17, -5, +04, 3)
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
    use EuclideanLaw::*;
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
        let ArithmeticRule::Euclid(working) = &step.rule else {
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
    let line =
        "arith parts: n = (n div -5)*-5 + n mod -5 by euclid identity(\r\n        n, -5\r\n    )";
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
