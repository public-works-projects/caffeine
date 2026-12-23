use super::{app, named, parse};
use crate::parser::{Document, LexemeKind, tokenize};
use caffeine_kernel::check;
use caffeine_kernel::syntax::{ArithmeticRule, DeclKind, Expr, Pos, ProofKind, ProofLine};
use caffeine_rational::{Budget, Rational};

fn named_spec(document: &Document) -> &DeclKind {
    &document
        .decls
        .iter()
        .find(|decl| decl.name == "t")
        .unwrap()
        .kind
}

#[test]
fn exact_real_numbers_keep_their_carrier_and_canonicalize() {
    let source = "spec t { show f(2, 2.0, 02/01, -2/6, -0.00, -0.50) = f() }\ntodo t";
    let document = parse(source).unwrap();
    let DeclKind::Theorem {
        goal: Expr::Eq(left, _),
        ..
    } = named_spec(&document)
    else {
        panic!("expected equality");
    };
    assert_eq!(
        **left,
        app(
            "f",
            [
                "$int.2",
                "$real.2/1",
                "$real.2/1",
                "$real.-1/3",
                "$real.0/1",
                "$real.-1/2"
            ]
            .into_iter()
            .map(named)
            .collect()
        )
    );
    let real = document
        .decls
        .iter()
        .find(|decl| decl.name == "Real")
        .unwrap();
    assert_eq!(real.pos, Pos::default());
    assert!(matches!(real.kind, DeclKind::Sort));
    assert_eq!(
        document
            .decls
            .iter()
            .filter(|d| d.name == "$real.2/1")
            .count(),
        1
    );
}

#[test]
fn shared_operators_keep_one_surface_tree_and_emit_typed_ranks() {
    let source = "spec t(n: Int) { show -n + 3 * n >= 0 }\ntodo t\n";
    let integer = parse(source).unwrap();
    assert_eq!(
        integer
            .decls
            .iter()
            .map(|d| d.name.as_str())
            .collect::<Vec<_>>(),
        [
            "Int", "$int.-1", "$int.0", "$int.3", "$int.add", "$int.ge", "$int.mul", "t"
        ]
    );
    let mixed = parse(&format!("{source}constant r: Real")).unwrap();
    assert_eq!(named_spec(&integer), named_spec(&mixed));
    let DeclKind::Theorem { goal, .. } = named_spec(&mixed) else {
        panic!("expected a theorem");
    };
    let negative = app("$scalar.neg", vec![named("n")]);
    let product = app("$scalar.mul", vec![named("$int.3"), named("n")]);
    let sum = app("$scalar.add", vec![negative, product]);
    assert_eq!(*goal, app("$scalar.ge", vec![sum, named("$int.0")]));
    for (head, inputs, output) in [
        ("$real.-1/1", Vec::new(), "Real"),
        ("$real.add", vec!["Real", "Real"], "Real"),
        ("$real.ge", vec!["Real", "Real"], "Bool"),
        ("$real.mul", vec!["Real", "Real"], "Real"),
    ] {
        let rank = mixed.decls.iter().find(|d| d.name == head).unwrap();
        assert_eq!(
            rank.kind,
            DeclKind::Function(
                inputs.into_iter().map(str::to_owned).collect(),
                output.into()
            )
        );
    }
    assert!(!mixed.decls.iter().any(|d| d.name.starts_with("$scalar.")));
}

#[test]
fn scalar_overloads_check_in_mixed_source_without_implicit_conversion() {
    let source = "spec t(n: Int, r: Real) { show (n + 1 = n + 1) and (r - 1.0 = r - 1.0) }\nproof t { close }";
    let accepted = parse(source).unwrap();
    assert!(check(&accepted.decls, Some("t")).is_ok());
    for changed in [
        source.replace("n + 1", "n + 1.0"),
        source.replace("r - 1.0", "r - 1"),
    ] {
        let mixed = parse(&changed).unwrap();
        let error = check(&mixed.decls, Some("t")).unwrap_err();
        assert!(error.message.contains("expected sort"), "{error:?}");
    }
}

#[test]
fn real_type_at_real_byte_positions_and_its_conditional_rank() {
    let source = "// Δ Real is a type\r\nspec t(x: List[Real]) @qid(Real) {\r\n    show forall y: Real. (if true then y else 0.1) = y\r\n}\r\ntodo t";
    let document = parse(source).unwrap();
    let offsets = source
        .match_indices("Real")
        .map(|(pos, _)| document.builtin_sort(pos))
        .collect::<Vec<_>>();
    assert_eq!(offsets, [false, true, false, true]);
    assert!(document.decls.iter().any(|d| d.name == "$ite.Real"
        && d.kind
            == DeclKind::Function(
                vec!["Bool".into(), "Real".into(), "Real".into()],
                "Real".into()
            )));
}

#[test]
fn lexer_keeps_rational_tokens_whole_and_preserves_comments_and_dots() {
    let source = "// ℝ\r\n-01/03 0.5 2. 1//comment";
    let tokens = tokenize(source);
    assert_eq!(
        tokens.iter().map(|t| (t.kind, t.text)).collect::<Vec<_>>(),
        [
            (LexemeKind::Comment, "// ℝ"),
            (LexemeKind::Symbol, "-"),
            (LexemeKind::Number, "01/03"),
            (LexemeKind::Number, "0.5"),
            (LexemeKind::Number, "2"),
            (LexemeKind::Symbol, "."),
            (LexemeKind::Number, "1"),
            (LexemeKind::Comment, "//comment"),
        ]
    );
    let fraction = tokens[2];
    assert_eq!((fraction.line, fraction.column, fraction.length), (1, 1, 5));
    assert_eq!(&source[fraction.start..fraction.end], "01/03");
}

#[test]
fn lin_reads_signed_exact_weights_without_activating_real_ranks() {
    let source = "spec t { show 0 = 0 }\nproof t {\n    arith result: 1 = 1 by lin -2/6 h, +00 h, 0.250 h\n}";
    let document = parse(source).unwrap();
    let DeclKind::Theorem { proof, .. } = named_spec(&document) else {
        panic!("expected a theorem");
    };
    let ProofKind::Close { lines, .. } = &proof.kind else {
        panic!("expected linear proof");
    };
    let [ProofLine::Arithmetic(row)] = lines.as_slice() else {
        panic!("expected a working line");
    };
    let ArithmeticRule::Lin(pairs) = &row.rule else {
        panic!("expected lin weights");
    };
    assert_eq!(
        pairs
            .iter()
            .map(|(weight, name)| (weight.as_str(), name.as_str()))
            .collect::<Vec<_>>(),
        [("-1/3", "h"), ("00", "h"), ("1/4", "h")]
    );
    assert!(!document.decls.iter().any(|decl| decl.name == "Real"));
}

#[test]
fn reject_invalid_rational_terms_rank_parameters_and_legacy_real_declarations() {
    for input in [
        "1/0",
        "0/0",
        "1/-2",
        "1 / 3",
        "1/ 3",
        "1 /3",
        "x/3",
        "1.0 / 3.0",
        ".5",
        "1.",
        "1e2",
        "1.2.3",
    ] {
        let source = format!("spec t {{ show {input} = 0.0 }}\ntodo t");
        assert!(parse(&source).is_err(), "{input}");
    }
    for source in [
        "sort Real",
        "data Real = mk",
        "data Other = Real",
        "constant Real: Int",
        "function f[Real](Real) -> Real",
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains("built-in sort"), "{error:?}");
    }
    for rule in ["lin 1/0 h", "round h 1/3", "round h 1.0"] {
        let source =
            format!("spec t {{ show 0 = 0 }}\nproof t {{\n    arith result: 1 = 1 by {rule}\n}}");
        assert!(parse(&source).is_err(), "{rule}");
    }
}

#[test]
fn rational_canonicalization_is_bounded_per_literal_and_across_the_document() {
    let maximum = format!("1/1{}", "0".repeat(1233));
    let mut work = Budget::new(1_000_000);
    Rational::parse(&maximum, &mut work).unwrap();
    let count = 16_000_000 / (1_000_000 - work.remaining());
    let source = |count| {
        let arguments = std::iter::repeat_n(maximum.as_str(), count).collect::<Vec<_>>();
        format!(
            "spec t {{ show f({}) = f() }}\ntodo t",
            arguments.join(", ")
        )
    };
    assert!(parse(&source(count)).is_ok());
    let error = parse(&source(count + 1)).unwrap_err();
    assert!(error.message.contains("size or work limit"));
    let too_wide = format!("spec t {{ show 1/1{} = 1.0 }}\ntodo t", "0".repeat(1234));
    let error = parse(&too_wide).unwrap_err();
    assert!(error.message.contains("size or work limit"));
}
