use super::{app, insert, named, parse};
use caffeine_kernel::syntax::{ArithmeticRule, DeclKind, Expr, Pos, ProofKind, ProofLine};

#[test]
fn reads_all_arithmetic_rules_and_preserves_reference_order() {
    let document = parse(
        "spec t(x: Int, y: Int) {
    hx: x >= 0
    hy: y >= 0
    show x + y >= 0
}
proof t {
    use h(x)
    arith diff: x-1 < x by norm
    arith bound: x + y >= 0 by lin -1 hx, 1 @1,
        1000000000000000000000000000000000000000 @goal
    arith lower: x >= 0 by round bound 2
    arith sign: x * x >= 0 by square x
    arith xy: x * y >= 0 by product hx hy
    arith scaled: x * y = 0 by scale eq y
    arith same: x = y by antisymm lo hi
    arith bits: x = y by word
    close
}",
    )
    .unwrap();
    let DeclKind::Theorem { proof, .. } = &document.decls.last().unwrap().kind else {
        panic!("expected theorem");
    };
    let ProofKind::Close {
        lines,
        complete: true,
    } = &proof.kind
    else {
        panic!("expected complete proof");
    };
    let [
        ProofLine::Use(first),
        ProofLine::Arithmetic(diff),
        rest @ ..,
    ] = lines.as_slice()
    else {
        panic!("expected a use followed by arithmetic lines");
    };
    assert_eq!(diff.pos, Pos { line: 8, column: 5 });
    assert_eq!(diff.name, "diff");
    assert_eq!(first.name, "h");
    use ArithmeticRule::*;
    assert_eq!(
        std::iter::once(diff.rule.clone())
            .chain(rest.iter().map(|line| match line {
                ProofLine::Arithmetic(step) => step.rule.clone(),
                _ => panic!("expected an arithmetic line"),
            }))
            .collect::<Vec<_>>(),
        [
            Norm,
            Lin(vec![
                ("-1".into(), "hx".into()),
                ("1".into(), "@1".into()),
                (
                    "1000000000000000000000000000000000000000".into(),
                    "@goal".into()
                )
            ]),
            Round("bound".into(), "2".into()),
            Square(named("x")),
            Product("hx".into(), "hy".into()),
            Scale("eq".into(), named("y")),
            Antisymm("lo".into(), "hi".into()),
            Word,
        ]
    );
}

#[test]
fn minus_uses_existing_ranks_with_consistent_precedence_and_signed_literals() {
    let neg = |term| app("$scalar.neg", vec![term]);
    let times = |left, right| app("$scalar.mul", vec![left, right]);
    let add = |left, right| app("$scalar.add", vec![left, right]);
    for operand in ["x-1*2", "x -1*2", "x- 1*2", "x - 1*2"] {
        assert_eq!(
            goal_for(operand),
            add(named("x"), neg(times(named("$int.1"), named("$int.2"))))
        );
    }
    assert_eq!(goal_for("-x*2"), times(neg(named("x")), named("$int.2")));
    assert_eq!(goal_for("x--1"), add(named("x"), neg(named("$int.-1"))));
    assert_eq!(
        goal_for("x-1-2"),
        add(add(named("x"), neg(named("$int.1"))), neg(named("$int.2")))
    );
    assert_eq!(goal_for("-001"), named("$int.-1"));
    assert_eq!(goal_for("-0"), named("$int.0"));
    assert_eq!(goal_for("-(1)"), neg(named("$int.1")));
}

fn goal_for(operand: &str) -> Expr {
    let input = format!("spec t(x: Int) {{\n    show {operand} = 0\n}}\ntodo t\n");
    let document = parse(&input).unwrap();
    let DeclKind::Theorem {
        goal: Expr::Eq(lhs, _),
        ..
    } = &document.decls.last().unwrap().kind
    else {
        panic!("expected an equality");
    };
    *lhs.clone()
}

#[test]
fn writes_arithmetic_in_an_induction_slot_without_touching_other_arms() {
    let source = "data N = Z | S(N)
spec t(n: N) { show n = n }
proof t {
    induction n {
        Z {
            close
        }
        S(k) {
            arith ih1: 0 = 0 by norm
        }
    }
}"
    .replace('\n', "\r\n");
    let document = parse(&source).unwrap();
    let DeclKind::Theorem { proof, .. } = &document.decls.last().unwrap().kind else {
        panic!("expected theorem");
    };
    let ProofKind::Induction { cases, .. } = &proof.kind else {
        panic!("expected induction");
    };
    assert_eq!(cases[1].hypotheses, ["ih2"]);
    let slot = &document.slots[1];
    assert_eq!(slot.case.as_deref(), Some("S"));
    let suggestion = "arith more: 1 = 1 by norm";
    let witness = "use h with ih2";
    let updated = insert(&source, slot, &[suggestion.into(), witness.into()]);
    assert_eq!(
        updated,
        source.replace(
            "0 by norm\r\n",
            &format!("0 by norm\r\n            {suggestion}\r\n            {witness}\r\n            close\r\n")
        )
    );
    let edited = parse(&updated).unwrap();
    assert!(edited.slots.iter().all(|slot| slot.complete));
    let DeclKind::Theorem { proof, .. } = &edited.decls.last().unwrap().kind else {
        panic!("expected theorem");
    };
    let ProofKind::Induction { cases, .. } = &proof.kind else {
        panic!("expected induction");
    };
    assert_eq!(cases[1].hypotheses, ["ih3"]);
    assert_eq!(
        insert(&source, slot, &[format!("{suggestion}\nclose")]),
        source
    );
}

#[test]
fn preserves_interleaving_and_leaves_bare_close_terminal() {
    let source = "spec t { show true }
proof t {
    use initial
    arith bound: 0 = 0 by norm
    allow extra
    use bound
    arith last: 0 = 0 by norm
    close
}
";
    let document = parse(source).unwrap();
    let DeclKind::Theorem { proof, .. } = &document.decls.last().unwrap().kind else {
        panic!("expected theorem");
    };
    let ProofKind::Close {
        lines,
        complete: true,
    } = &proof.kind
    else {
        panic!("expected complete proof");
    };
    let [
        ProofLine::Use(first),
        ProofLine::Arithmetic(bound),
        ProofLine::Use(second),
        ProofLine::Arithmetic(last),
    ] = lines.as_slice()
    else {
        panic!("expected alternating uses and arithmetic");
    };
    assert_eq!(first.name, "initial");
    assert_eq!(second.name, bound.name);
    assert_eq!(last.name, "last");
    let [slot] = document.slots.as_slice() else {
        panic!("expected one proof slot");
    };
    assert_eq!(
        slot.allows.iter().cloned().collect::<Vec<_>>(),
        [(Pos { line: 5, column: 5 }, "extra".into())]
    );
    assert_eq!(&source[slot.insert..slot.body_end], "    close");
    assert!(source[slot.body_start..slot.body_end].starts_with("use initial\n"));
    assert!(parse(&source.replace("    close\n", "    close\n    use bound\n")).is_err());
}

#[test]
fn rejects_malformed_arithmetic() {
    for line in [
        "arith h: 0 = 0 by norm extra",
        "arith h: 0 = 0 by unknown",
        "arith h: 0 = 0 by lin",
        "arith h: 0 = 0 by lin - h",
        "arith h: 0 = 0 by lin 1 @0",
        "arith h: 0 = 0 by lin 1 @other",
        "arith h: 0 = 0 by lin 1 @ 1",
        "arith h: 0 = 0 by round h",
        "arith h: 0 = 0 by\n    norm",
    ] {
        let input = format!("spec t {{ show true }}\nproof t {{\n    {line}\n    close\n}}\n");
        assert!(parse(&input).is_err(), "{line}");
    }
}

#[test]
fn arithmetic_proofs_never_get_a_snapshot_sidecar() {
    let source = "spec {\n    show false\n}\n";
    assert!(parse(source).unwrap().snapshot.is_some());
    let working = "    arith h: 0 = 0 by norm\n";
    for anonymous in [
        source.replace("show false\n", &format!("show false\n{working}")),
        source.replace("    show false\n", &format!("{working}    show false\n")),
    ] {
        assert!(
            parse(&anonymous)
                .unwrap_err()
                .message
                .contains("anonymous ")
        );
    }
    let source = format!("spec t {{ show false }}\nproof t {{\n{working}}}\n");
    let document = parse(&source).unwrap();
    assert!(document.snapshot.is_none());
    let DeclKind::Theorem { proof, .. } = &document.decls.last().unwrap().kind else {
        panic!("expected ordinary theorem");
    };
    assert!(matches!(&proof.kind, ProofKind::Close { lines, .. }
        if matches!(lines.as_slice(), [ProofLine::Arithmetic(_)])));
}

#[test]
fn int_is_reserved_for_the_builtin_sort() {
    for source in ["sort Int", "data Int = Z", "data Other = Int"] {
        assert_eq!(
            parse(source).unwrap_err().message,
            "`Int` is a built-in sort"
        );
    }
    assert!(parse("constant x: Int\nspec t { show x = 0 }\ntodo t").is_ok());
}
