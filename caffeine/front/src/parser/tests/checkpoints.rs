use super::{insert, parse};
use caffeine_kernel::syntax::{DeclKind, Expr, Pos, ProofKind, ProofLine};

#[test]
fn explicit_checks_are_ordered_statements_with_independent_edit_slots() {
    let source = "spec t { show true }
proof t {
    allow previous
    use previous
    close
        (true implies true) // statement ends before comment
    .
    allow newer
    close true
    close
}
";
    let document = parse(source).unwrap();
    let DeclKind::Theorem { proof, .. } = &document.decls[0].kind else {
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
        ProofLine::Use(_),
        ProofLine::Check { pos, statement },
        ProofLine::Check { .. },
    ] = lines.as_slice()
    else {
        panic!("expected one use and two checks");
    };
    assert_eq!(*pos, Pos { line: 5, column: 5 });
    assert!(matches!(statement, Expr::Imp(..)));
    let [early, late, final_slot] = document.slots.as_slice() else {
        panic!("expected two check slots and one final slot");
    };
    assert_eq!(
        [early.check, late.check, final_slot.check],
        [Some(0), Some(1), None]
    );
    assert!(document.slots.iter().all(|slot| slot.complete));
    assert_eq!(
        &source[early.body_start..early.body_end],
        "close\n        (true implies true)"
    );
    assert_eq!(&source[late.body_start..late.body_end], "close true");
    assert_eq!(early.allows.iter().next().unwrap().1, "previous");
    assert_eq!(late.allows.iter().next().unwrap().1, "newer");
    assert_eq!(final_slot.allows.iter().next().unwrap().1, "newer");
    let edited = insert(source, late, &["use offered".into()]);
    assert_eq!(
        edited,
        source.replace("    close true", "    use offered\n    close true")
    );
    assert_eq!(parse(&edited).unwrap().slots.len(), 3);
}

#[test]
fn cursor_at_a_dot_loses_only_completed_search_offers() {
    let source = "spec t { show true }
proof t {
    allow previous
    close true
    . // reset
    allow later
    use later
}
";
    let document = parse(source).unwrap();
    let dot = source.find('.').unwrap();
    let before = document.point_at(dot).unwrap();
    assert_eq!(before.span, dot..dot + 1);
    assert_eq!(before.lines, 1);
    assert_eq!(before.allows[0].0, "previous");
    let after = document.point_at(dot + 1).unwrap();
    assert_eq!(after.lines, 1);
    assert!(!after.closed);
    assert!(after.allows.is_empty());
    let at_use = document
        .point_at(source.find("use later").unwrap())
        .unwrap();
    assert_eq!(at_use.lines, 1);
    assert_eq!(at_use.allows[0].0, "later");
    assert_eq!(
        document.search_events("t", None),
        [
            (Pos { line: 3, column: 5 }, Some("previous".into())),
            (Pos { line: 5, column: 5 }, None),
            (Pos { line: 6, column: 5 }, Some("later".into())),
        ]
    );
}

#[test]
fn reset_in_one_arm_neither_changes_its_sibling_nor_erases_written_events() {
    let source = "data N = Z | S(N)
spec t(n: N) { show n = n }
proof t {
    allow discarded
    .
    allow shared
    induction n {
        Z {
            close true
            .
            close true
            allow local
            close
        }
        S(k) {
            close true
            close
        }
    }
}
";
    let document = parse(source).unwrap();
    let slots: Vec<_> = document
        .slots
        .iter()
        .map(|slot| {
            (
                slot.case.as_deref(),
                slot.check,
                slot.allows
                    .iter()
                    .map(|(_, name)| name.as_str())
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    assert_eq!(
        slots,
        [
            (Some("Z"), Some(0), vec!["shared"]),
            (Some("Z"), Some(1), vec![]),
            (Some("Z"), None, vec!["local"]),
            (Some("S"), Some(0), vec!["shared"]),
            (Some("S"), None, vec!["shared"]),
        ]
    );
    let names = |case| {
        document
            .search_events("t", Some(case))
            .into_iter()
            .map(|(_, name)| name)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        names("Z"),
        [
            Some("discarded".into()),
            None,
            Some("shared".into()),
            None,
            Some("local".into())
        ]
    );
    assert_eq!(
        names("S"),
        [Some("discarded".into()), None, Some("shared".into())]
    );
}

#[test]
fn inline_check_does_not_finish_the_outer_proof() {
    let source = "spec t { show false }\nproof t { close not false }";
    let document = parse(source).unwrap();
    let [check, final_slot] = document.slots.as_slice() else {
        panic!("expected explicit check and open final goal");
    };
    assert_eq!(&source[check.body_start..check.body_end], "close not false");
    assert_eq!(check.check, Some(0));
    assert!(check.complete);
    assert_eq!(final_slot.check, None);
    assert!(!final_slot.complete);
    let point = document.point_at(final_slot.insert).unwrap();
    assert_eq!(point.lines, 1);
    assert!(!point.closed);
}

#[test]
fn malformed_check_and_reset_statements_are_rejected() {
    for line in ["close ()", ". value", "close\n    true"] {
        let source = format!("spec t {{ show true }}\nproof t {{\n    {line}\n}}\n");
        assert!(parse(&source).is_err(), "{line}");
    }
    let snapshot = "spec {\n    .\n    show false\n}\n";
    assert!(parse(snapshot).is_err());
}
