use super::{app, insert, named, parse};
use caffeine_kernel::syntax::{BranchTest, DeclKind, Proof, ProofKind, ProofLine};

fn theorem(document: &super::super::Document) -> &Proof {
    let declaration = document.decls.iter().find(|decl| decl.name == "t").unwrap();
    let DeclKind::Theorem { proof, .. } = &declaration.kind else {
        panic!("expected theorem");
    };
    proof
}

#[test]
fn compare_is_an_ordinary_scrutinee_in_all_six_arm_orders() {
    for expected in [
        ["Less", "Equal", "Greater"],
        ["Less", "Greater", "Equal"],
        ["Equal", "Less", "Greater"],
        ["Equal", "Greater", "Less"],
        ["Greater", "Less", "Equal"],
        ["Greater", "Equal", "Less"],
    ] {
        let arms = expected.map(|name| format!("{name} {{}}")).join(" ");
        let source = format!(
            "spec t(x: Int, y: Int) {{ show x = x }}\nproof t {{ match compare(x, y) {{ {arms} }} close }}"
        );
        let document = parse(&source).unwrap();
        let ProofKind::Guarded {
            prefix,
            test: BranchTest::Match { value, patterns },
            arms,
            close: true,
        } = &theorem(&document).kind
        else {
            panic!("expected expression match");
        };
        assert!(prefix.is_empty());
        assert_eq!(**value, app("compare", vec![named("x"), named("y")]));
        assert_eq!(*patterns, expected.map(|name| (name.to_owned(), vec![])));
        assert_eq!(arms.len(), 3);
        for (index, constructor) in expected.into_iter().enumerate() {
            assert_eq!(document.slots[index].case.as_deref(), Some(constructor));
            assert!(document.slots[index].complete);
            let header = document.arm_span("t", &[index]).unwrap();
            assert_eq!(&source[header.clone()], constructor);
            assert_eq!(document.point_at(header.start).unwrap().path, [index]);
        }
        assert_eq!(
            &source[document.guard_span("t", 0).unwrap()],
            "compare(x, y)"
        );
        assert!(document.has_ordering());
        assert!(
            !document
                .authored()
                .iter()
                .any(|decl| decl.name == "$int.lt")
        );
    }
}

#[test]
fn expression_match_preserves_checkpoint_slots_and_inherited_offers() {
    let source = "function operand(Int) -> Int
spec t(x: Int, y: Int) { show x = x }
proof t {
    allow shared
    use ready(operand(x))
    close x = x
    match compare(operand(x),
        y) {
        Greater { close }
        Equal {
            .
            allow local
        }
        Less {}
    }
    close
}
";
    let document = parse(source).unwrap();
    let ProofKind::Guarded {
        prefix,
        test: BranchTest::Match { value, .. },
        arms,
        ..
    } = &theorem(&document).kind
    else {
        panic!("expected expression match");
    };
    assert_eq!(
        **value,
        app(
            "compare",
            vec![app("operand", vec![named("x")]), named("y")]
        )
    );
    assert!(matches!(
        prefix.as_slice(),
        [ProofLine::Use(_), ProofLine::Check { .. }]
    ));
    assert!(matches!(
        arms[0].proof.kind,
        ProofKind::Close { complete: true, .. }
    ));
    assert!(matches!(
        arms[1].proof.kind,
        ProofKind::Close {
            complete: false,
            ..
        }
    ));
    let guard = document.guard_span("t", 0).unwrap();
    assert_eq!(&source[guard.clone()], "compare(operand(x),\n        y)");
    assert!(document.guard_span("t", 1).is_none());
    let before_split = document.point_at(guard.start).unwrap();
    assert!(before_split.path.is_empty());
    assert_eq!(before_split.lines, 2);
    let slots = &document.slots;
    assert_eq!(slots.len(), 4);
    assert_eq!(slots[0].case, None);
    assert_eq!(slots[0].check, Some(0));
    for (slot, expected) in slots.iter().zip(["shared", "shared", "local", "shared"]) {
        assert!(slot.complete);
        assert_eq!(slot.allows.iter().next().unwrap().1, expected);
    }
}

#[test]
fn generic_and_conditional_scrutinees_keep_scoped_field_ranges_and_edits() {
    let source = "data Tree[A] = Leaf(A) | Fork(Tree[A], Tree[A])
function nodes[A](A) -> Tree[A]
spec t(x: Int, y: Int, flag: Bool) { show x = x }
proof t {
    match if flag then nodes[Int](x) else nodes[Int](y) {
        Fork(left, right) {}
        Leaf(ζ) {}
    }
    close
}
";
    let document = parse(source).unwrap();
    let ProofKind::Guarded {
        test: BranchTest::Match { value, patterns },
        ..
    } = &theorem(&document).kind
    else {
        panic!("expected expression match");
    };
    assert_eq!(
        **value,
        app(
            "$ite",
            vec![
                named("flag"),
                app("nodes[Int]", vec![named("x")]),
                app("nodes[Int]", vec![named("y")])
            ]
        )
    );
    assert_eq!(
        &source[document.guard_span("t", 0).unwrap()],
        "if flag then nodes[Int](x) else nodes[Int](y)"
    );
    assert_eq!(
        patterns[0],
        ("Fork".into(), vec!["left".into(), "right".into()])
    );
    assert_eq!(patterns[1], ("Leaf".into(), vec!["ζ".into()]));
    for (index, header, field, sibling) in [
        (0, "Fork(left, right)", "right", "ζ"),
        (1, "Leaf(ζ)", "ζ", "right"),
    ] {
        let range = document.arm_span("t", &[index]).unwrap();
        assert_eq!(&source[range.clone()], header);
        let point = document.point_at(range.start).unwrap();
        assert_eq!(point.path, [index]);
        let bindings = document.binding_spans(source, &point, std::iter::empty());
        assert_eq!(&source[bindings[field].clone()], field);
        assert!(!bindings.contains_key(sibling));
    }
    let inserted = insert(source, &document.slots[1], &["use ready(ζ)".into()]);
    let edited = parse(&inserted).unwrap();
    assert!(
        inserted.contains("Leaf(ζ) {\n            use ready(ζ)"),
        "{inserted}"
    );
    assert_eq!(edited.slots[1].case.as_deref(), Some("Leaf"));
    assert!(edited.slots[1].complete);
    assert_eq!(inserted.matches("close").count(), 1);
}

#[test]
fn only_an_unprefixed_bare_parameter_keeps_the_legacy_match() {
    for (prefix, value, legacy) in [
        ("", "x", true),
        ("allow shared\n    ", "x", true),
        ("use partial(x)\n    ", "x", false),
        ("", "(x)", false),
        ("", "global", false),
    ] {
        let source = format!(
            "data Outcome = Start | End\nconstant global: Outcome\nspec t(x: Outcome) {{ true }}\nproof t {{\n    {prefix}match {value} {{ Start {{}} End {{}} }} close\n}}"
        );
        let document = parse(&source).unwrap();
        if legacy {
            assert!(matches!(&theorem(&document).kind, ProofKind::Match { var, .. } if var == "x"));
            assert!(document.guard_span("t", 0).is_none());
        } else {
            assert!(matches!(
                &theorem(&document).kind,
                ProofKind::Guarded {
                    test: BranchTest::Match { .. },
                    ..
                }
            ));
            assert_eq!(&source[document.guard_span("t", 0).unwrap()], value);
        }
    }
}

#[test]
fn expression_matches_reject_invalid_patterns_without_special_comparison_grammar() {
    for (arms, phrase) in [
        ("", "a constructor arm"),
        ("Leaf {} Leaf {}", "repeated constructor arm `Leaf`"),
        ("Leaf(x) with ih {}", "cannot bind induction hypotheses"),
        ("Leaf[Int](x) {}", "write a bare constructor name"),
    ] {
        let source = format!("spec t(x: Int) {{ true }}\nproof t {{ match f(x) {{ {arms} }} }}");
        let error = parse(&source).expect_err("malformed expression match");
        assert!(error.message.contains(phrase), "{error:?}");
    }
}

#[test]
fn replay_of_a_noncomparison_scrutinee_uses_the_constructor_equalities() {
    let source = "data Outcome = Start | End
function pick(Int) -> Outcome
spec t(x: Int) { show pick(x) = Start or pick(x) = End }
proof t {
    match pick(x) { Start { close } End { close } }
}";
    let document = parse(source).unwrap();
    let result = caffeine_kernel::check(&document.decls, Some("t")).unwrap();
    assert_eq!(result.len(), 1);
    assert!(result[0].axioms.is_empty());
}
