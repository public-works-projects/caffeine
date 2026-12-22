use super::{app, named, parse};
use caffeine_kernel::{
    check,
    syntax::{DeclKind, Expr, Pos, ProofKind},
};

const SEPARATE_STEPS: &str = "sort A
function f(A) -> A
predicate P(A)
spec step(x: A) {
    P(x) implies P(f(x))
    trigger P(x)
}
spec twice(a: A) {
    h: P(a)
    show P(f(f(a)))
}
postulate step
proof twice {
    allow step
    use step(a)
    allow opaque
    use step(f(a))
    close
}
spec pending { false }
todo pending
";

#[test]
fn named_statements_keep_triggers_and_lower_to_their_justifications() {
    let document = parse(SEPARATE_STEPS).unwrap();
    let kind = |name: &str| {
        &document
            .decls
            .iter()
            .find(|decl| decl.name == name)
            .unwrap()
            .kind
    };
    assert!(matches!(kind("step"), DeclKind::Axiom(..)));
    assert_eq!(document.trigger_binders["step"][0].name, "x");
    assert_eq!(
        document.triggers["step"],
        [vec![app("P", vec![named("x")])]]
    );
    let DeclKind::Theorem { proof, .. } = kind("twice") else {
        unreachable!()
    };
    let ProofKind::Close { lines, complete } = &proof.kind else {
        unreachable!()
    };
    assert!(*complete);
    assert_eq!(
        lines
            .iter()
            .map(|line| line.as_use().unwrap().name.as_str())
            .collect::<Vec<_>>(),
        ["step", "step"]
    );
    assert_eq!(
        document.slots[0].allows.iter().cloned().collect::<Vec<_>>(),
        [
            (
                Pos {
                    line: 14,
                    column: 5
                },
                "step".into()
            ),
            (
                Pos {
                    line: 16,
                    column: 5
                },
                "opaque".into()
            )
        ]
    );
    assert!(
        matches!(kind("pending"), DeclKind::Theorem { proof, .. } if proof.kind == ProofKind::Todo)
    );
    assert!(check(&document.decls, Some("twice")).is_ok());
}

#[test]
fn justifications_can_precede_statements_without_moving_declarations() {
    let source = "proof later {
    use premise
    close
}
postulate premise
spec premise { true }
spec later { show true }
";
    let document = parse(source).unwrap();
    assert_eq!(
        document
            .decls
            .iter()
            .map(|d| d.name.as_str())
            .collect::<Vec<_>>(),
        ["premise", "later"]
    );
    assert!(check(&document.decls, None).is_ok());
    let slot = &document.slots[0];
    assert_eq!(slot.theorem, "later");
    assert_eq!(
        &source[slot.body_start..slot.body_end],
        "use premise\n    close"
    );
}

#[test]
fn postulated_premise_form_preserves_source_implication_order() {
    let document = parse(
        "spec chain(x: Bool, y: Bool) {\n    h: x\n    k: y\n    show false\n}\npostulate chain\n",
    )
    .unwrap();
    let DeclKind::Axiom(params, formula) = &document.decls[0].kind else {
        unreachable!()
    };
    assert_eq!(params[0].name, "x");
    assert_eq!(
        formula,
        &Expr::Imp(
            Box::new(named("x")),
            Box::new(Expr::Imp(Box::new(named("y")), Box::new(Expr::False)))
        )
    );
}

#[test]
fn each_spec_has_exactly_one_matching_justification() {
    for (source, expected) in [
        ("spec p { true }", "needs a proof, postulate or todo"),
        ("todo absent", "no spec named"),
        ("proof absent { close }", "no spec named"),
        (
            "spec p { true }\npostulate p\ntodo p",
            "already has a justification",
        ),
        (
            "spec p { true }\nproof p { close }\nproof p { close }",
            "already has a justification",
        ),
        (
            "spec p { true }\nspec p { true }\npostulate p",
            "duplicate spec",
        ),
        (
            "spec p {\n    h: true\n}\ntodo p",
            "one statement or `show`",
        ),
        ("spec p { true }\nproof p {\n    close", "after proof body"),
    ] {
        let err = parse(source).unwrap_err();
        assert!(err.message.contains(expected), "{source}: {err:?}");
    }
}

#[test]
fn each_induction_arm_inherits_the_header_allows_and_keeps_local_order() {
    let source = "data Nat = Z | S(Nat)
spec reflexive(n: Nat) { show n = n }
proof reflexive {
    allow first
    allow second
    induction n {
        Z {
            allow base
            close
        }
        S(k) {
            use ih1
            allow step
            allow first
            close
        }
    }
}
";
    let document = parse(source).unwrap();
    let [base, step] = document.slots.as_slice() else {
        unreachable!()
    };
    let labels = |slot: &super::super::Slot| {
        slot.allows
            .iter()
            .map(|(pos, name)| (pos.line, name.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        labels(base),
        [
            (4, "first".into()),
            (5, "second".into()),
            (8, "base".into())
        ]
    );
    assert_eq!(
        labels(step),
        [
            (4, "first".into()),
            (5, "second".into()),
            (13, "step".into()),
            (14, "first".into())
        ]
    );
    assert_eq!(base.case.as_deref(), Some("Z"));
    assert!(source[step.body_start..step.body_end].starts_with("use ih1"));
    assert!(check(&document.decls, None).is_ok());
}

#[test]
fn allow_does_not_supply_a_checked_fact() {
    let source = "spec h { false }\npostulate h\nspec p { show false }\nproof p {\n    allow h\n    close\n}\n";
    let document = parse(source).unwrap();
    assert_eq!(document.slots[0].allows.iter().next().unwrap().1, "h");
    assert!(check(&document.decls, Some("p")).is_err());
}

#[test]
fn removed_guard_notation_is_rejected_but_conditional_terms_remain() {
    for fact in [
        "true if false",
        "if true {\n        false\n    }",
        "unless true {\n        false\n    }",
    ] {
        let source = format!("spec p {{\n    {fact}\n}}\npostulate p");
        assert!(parse(&source).is_err(), "{source}");
    }
    assert!(parse("spec p { if true then false else true }\npostulate p").is_ok());
    assert!(parse("sort unless").is_ok());
}
