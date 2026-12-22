use super::{app, named, parse};
use caffeine_kernel::{
    check, close_cases,
    syntax::{DeclKind, Expr, Pos, ProofKind},
};

#[test]
fn reopened_snapshot_keeps_the_exact_text_and_an_open_checked_shape() {
    let source = "sort A
constant x: A
predicate P(A)

spec {
    spec step(x: A) {
        P(x)
        trigger P(x)
    }
    P(x)

    show false
}
";
    let document = parse(source).unwrap();
    assert_eq!(document.snapshot.as_deref(), Some(source));
    let theorem = document.decls.last().unwrap();
    let DeclKind::Theorem { requires, .. } = &theorem.kind else {
        panic!("expected the retained theorem");
    };
    let Expr::Forall(binder, body) = &requires[0].1 else {
        panic!("expected the retained quantified premise");
    };
    assert_ne!(binder.name, "x");
    assert_eq!(**body, app("P", vec![named(&binder.name)]));
    assert_eq!(requires[1].1, app("P", vec![named("x")]));
    assert_eq!(
        document.triggers[&format!("{}/step", theorem.name)][0],
        [app("P", vec![named("x")])]
    );
    assert_eq!(
        document.trigger_binders[&format!("{}/step", theorem.name)][0].name,
        "x"
    );
    let cases = close_cases(&document.decls, &theorem.name).unwrap();
    assert_eq!(cases.len(), 1);
    assert!(cases[0].open.is_some());
    assert!(check(&document.decls, Some(&theorem.name)).is_err());
}

#[test]
fn nested_snapshot_shadowing_resolves_the_nearest_binder() {
    let source = "sort A
constant x: A
predicate P(A)

spec {
    (forall x: A @qid(#17). (forall x: A. P(x)) implies P(x))

    show false
}
";
    let document = parse(source).unwrap();
    assert_eq!(document.snapshot.as_deref(), Some(source));
    let theorem = document.decls.last().unwrap();
    let DeclKind::Theorem { requires, .. } = &theorem.kind else {
        unreachable!()
    };
    let Expr::Forall(outer, body) = &requires[0].1 else {
        unreachable!()
    };
    let Expr::Imp(left, right) = body.as_ref() else {
        unreachable!()
    };
    let Expr::Forall(inner, child) = left.as_ref() else {
        unreachable!()
    };
    assert_ne!(inner.name, outer.name);
    assert_eq!(**child, app("P", vec![named(&inner.name)]));
    assert_eq!(**right, app("P", vec![named(&outer.name)]));
    assert_eq!(document.annotations[0].qid.as_deref(), Some("#17"));
    assert!(
        close_cases(&document.decls, &theorem.name).unwrap()[0]
            .open
            .is_some()
    );
}

#[test]
fn only_verified_anonymous_specs_are_snapshots() {
    for source in [
        "spec ordinary { show false }\nproof ordinary {}",
        "spec t() { show false }\ntodo t",
        "spec t {\n    h: true\n    show false\n}\nproof t { close }",
        "// spec {\nspec t { show false }\nproof t {}",
        "spec first { show true }\nproof first { close }\nspec last { show false }\ntodo last",
    ] {
        let document = parse(source).unwrap();
        assert!(document.snapshot.is_none(), "{source}");
        assert!(!document.decls.is_empty());
    }
    for source in [
        "spec {\n    show false\n    close\n}\n",
        "spec {\n    h: true\n    show false\n}\n",
        "spec {\n    show false or\n        false\n}\n",
        "spec {\n    show true\n}\n",
        "spec first { show true }\nproof first { close }\nspec {\n    show false\n}\n",
        "spec {\n    show false\n}\nproof t {}",
        "spec {\n    show false\n}\nconstant late: Bool",
    ] {
        assert!(
            parse(source).unwrap_err().message.contains("anonymous "),
            "{source}"
        );
    }
}

#[test]
fn copied_flat_and_nested_disjunctions_reopen_distinct_smt_trees() {
    let source =
        "spec {\n    false or true or false\n    false or (true or false)\n\n    show false\n}\n";
    let document = parse(source).unwrap();
    let script =
        caffeine_discovery::snapshot::reopen(document.snapshot.as_deref().unwrap()).unwrap();
    assert!(script.contains("(or false true false)"), "{script}");
    assert!(script.contains("(or false (or true false))"), "{script}");
}

#[test]
fn multiplication_takes_precedence_over_addition_and_replays_as_opaque_int() {
    let source = "
spec t { show 2 + 3 * 4 = 2 + (3 * 4) }
proof t { close }
";
    let document = parse(source).unwrap();
    assert!(document.decls.iter().any(|d| d.name == "$int.mul"
        && d.kind == DeclKind::Function(vec!["Int".into(), "Int".into()], "Int".into())));
    assert!(check(&document.decls, Some("t")).is_ok());
    let unchanged = parse(&source.replace("2 + (3 * 4)", "(2 + 3) * 4")).unwrap();
    assert!(check(&unchanged.decls, Some("t")).is_err());
}

#[test]
fn long_disjunctions_are_bounded_and_kept() {
    let disjunction = vec!["false"; 100].join(" or ");
    let source = format!("spec t {{\n    {disjunction}\n    show true\n}}\nproof t {{ close }}\n");
    let document = parse(&source).unwrap();
    let DeclKind::Theorem { requires, .. } = &document.decls[0].kind else {
        unreachable!()
    };
    assert_eq!(or_leaves(&requires[0].1), 100);
    let excessive = vec!["false"; 130].join(" or ");
    assert!(parse(&source.replace(&disjunction, &excessive)).is_err());
}

fn or_leaves(expr: &Expr) -> usize {
    match expr {
        Expr::Or(left, right) => or_leaves(left) + or_leaves(right),
        _ => 1,
    }
}

#[test]
fn stacked_quantifiers_and_operator_spines_hit_the_expression_depth_bound() {
    let binders = (0..60)
        .map(|index| format!("p{index}: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let quantifiers = format!("exists {binders}. ").repeat(20);
    let arithmetic = vec!["1"; 120].join(" + ");
    let conjunction = vec!["true"; 90].join(" and ");
    let goals = [
        format!("{quantifiers}false"),
        format!("(({arithmetic}) + {arithmetic}) + {arithmetic} = 1"),
        conjunction,
    ];
    for goal in goals {
        let source = format!("spec t {{\n    show {goal}\n}}\ntodo t\n");
        let err = parse(&source).unwrap_err();
        assert!(err.message.contains("expression depth"), "{err:?}");
    }
}

#[test]
fn shallow_wide_applications_remain_accepted() {
    let ranks = vec!["A"; 1100].join(", ");
    let args = vec!["w"; 1100].join(", ");
    let source = format!(
        "sort A\nfunction wide({ranks}) -> A\nfunction wrap(A) -> A\n\
         spec t(a: A) {{\n    h: forall w: A. wrap((wide({args}))) = a\n    show true\n}}\nproof t {{ close }}\n"
    );
    let document = parse(&source).unwrap();
    assert!(check(&document.decls, Some("t")).is_ok());
}

#[test]
fn local_spec_wrappers_share_the_expression_depth_bound() {
    let wide = (0..260)
        .map(|i| format!("b{i}: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        "spec t {{\n    spec local({wide}) {{ true }}\n    show true\n}}\nproof t {{ close }}\n"
    );
    let err = parse(&source).unwrap_err();
    assert!(err.message.contains("expression depth"), "{err:?}");
}

#[test]
fn omitted_induction_hypotheses_can_be_referenced_without_shadowing() {
    let source = "data Nat = Z | S(Nat)
spec ih1() { true }
postulate ih1
spec witness() { exists a: Nat. a = a }
postulate witness
spec t(n: Nat, ih2: Bool) {
    ih3: true
    show n = n
}
proof t {
    induction n {
        Z { close }
        S(ih4) {
            use witness with ih5
            use ih6
            close
        }
    }
}
";
    let document = parse(source).unwrap();
    let DeclKind::Theorem { proof, .. } = &document.decls[3].kind else {
        unreachable!()
    };
    let ProofKind::Induction { cases, .. } = &proof.kind else {
        unreachable!()
    };
    assert_eq!(cases[1].hypotheses, ["ih6"]);
    assert!(check(&document.decls, Some("t")).is_ok());
}

#[test]
fn proof_and_use_positions_point_to_their_own_tokens() {
    let with_close = "spec t { show false }\nproof t {\n    use r\n    close\n}\n";
    let without_close = with_close.replace("    close\n", "");
    for (source, expected_column) in [(with_close, 5), (&without_close, 1)] {
        let document = parse(source).unwrap();
        let DeclKind::Theorem { proof, .. } = &document.decls[0].kind else {
            unreachable!()
        };
        assert_eq!(
            proof.pos,
            Pos {
                line: 4,
                column: expected_column
            }
        );
        let ProofKind::Close { lines, .. } = &proof.kind else {
            unreachable!()
        };
        assert_eq!(lines[0].as_use().unwrap().pos, Pos { line: 3, column: 5 });
    }
}
