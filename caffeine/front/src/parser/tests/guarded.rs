use super::{insert, parse};
use caffeine_kernel::syntax::{BranchTest, DeclKind, Expr, Pos, ProofKind, ProofLine};

const GUARDED: &str = "spec t(p: Bool, q: Bool) { show true }
proof t {
    allow old
    use h
    arith reflexive: 0 = 0 by norm
    close true
    .
    allow shared
    if if p then q else p {
        close true
        use reflexive
    } else {
        .
        allow local
        close true
        close
    }
    close
}
";

#[test]
fn conditional_keeps_the_shared_prefix_and_local_check_ordinals() {
    let document = parse(GUARDED).unwrap();
    let DeclKind::Theorem { proof, .. } = &document
        .decls
        .iter()
        .find(|decl| decl.name == "t")
        .unwrap()
        .kind
    else {
        panic!("expected proof");
    };
    let ProofKind::Guarded {
        prefix,
        test: BranchTest::If(test),
        arms,
        close: true,
    } = &proof.kind
    else {
        panic!("expected an if with a shared close");
    };
    assert_eq!(proof.pos, Pos { line: 9, column: 5 });
    assert!(matches!(test, Expr::App(_, branches) if branches.len() == 3));
    assert!(matches!(
        prefix.as_slice(),
        [
            ProofLine::Use(_),
            ProofLine::Arithmetic(_),
            ProofLine::Check { .. }
        ]
    ));
    let [positive, negative] = arms.as_slice() else {
        panic!("expected exactly two arms");
    };
    assert_eq!(positive.pos, proof.pos);
    assert_eq!(
        negative.pos,
        Pos {
            line: 12,
            column: 7
        }
    );
    assert!(
        matches!(&positive.proof.kind, ProofKind::Close { lines, complete: false }
        if matches!(lines.as_slice(), [ProofLine::Check { .. }, ProofLine::Use(_)]))
    );
    assert!(
        matches!(&negative.proof.kind, ProofKind::Close { lines, complete: true }
        if matches!(lines.as_slice(), [ProofLine::Check { .. }]))
    );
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
            (None, Some(0), vec!["old"]),
            (Some("if"), Some(0), vec!["shared"]),
            (Some("if"), None, vec!["shared"]),
            (Some("else"), Some(0), vec!["local"]),
            (Some("else"), None, vec!["local"]),
        ]
    );
}

#[test]
fn cursor_on_a_guard_enters_the_positive_header() {
    let document = parse(GUARDED).unwrap();
    let guard = document.guard_span("t", 0).unwrap();
    assert_eq!(&GUARDED[guard.clone()], "if p then q else p");
    assert!(document.guard_span("t", 1).is_none());
    let at_guard = document.point_at(guard.start + 3).unwrap();
    assert_eq!(at_guard.path, [0]);
    assert_eq!(at_guard.lines, 0);
    assert_eq!(&GUARDED[at_guard.span], "if if p then q else p");
    let else_header = document.arm_span("t", &[1]).unwrap();
    let at_else = document.point_at(else_header.start).unwrap();
    assert_eq!(at_else.path, [1]);
    assert_eq!(at_else.span, else_header);
    let outer_close = GUARDED.rfind("close").unwrap();
    let at_close = document.point_at(outer_close).unwrap();
    assert!(at_close.path.is_empty());
    assert!(at_close.after_split);
    assert_eq!(at_close.lines, 3);
    assert!(!at_close.closed);
    assert!(document.point_at(outer_close + 5).unwrap().closed);
}

#[test]
fn editing_a_missing_else_preserves_comments_and_reuses_the_outer_close() {
    let source = "spec t(p: Bool) { show true }
proof t {
    if p {} // keep this
    close
}
"
    .replace('\n', "\r\n");
    let document = parse(&source).unwrap();
    let [_, negative] = document.slots.as_slice() else {
        panic!("expected the two final arm slots");
    };
    assert_eq!(negative.case.as_deref(), Some("else"));
    assert_eq!(negative.body_start, negative.body_end);
    assert!(negative.complete);
    assert!(document.arm_span("t", &[1]).is_none());
    let edited = insert(&source, negative, &["use h".into()]);
    assert_eq!(
        edited,
        source.replace(
            "    close\r\n",
            "    else {\r\n        use h\r\n    }\r\n    close\r\n"
        )
    );
    let parsed = parse(&edited).unwrap();
    assert_eq!(&edited[parsed.arm_span("t", &[1]).unwrap()], "else");
    assert_eq!(edited.matches("close").count(), 1);
}

#[test]
fn editing_an_uncovered_implicit_arm_adds_its_local_close() {
    let source = "spec t(p: Bool) { show true }\nproof t { if p { close } }";
    let document = parse(source).unwrap();
    let negative = &document.slots[1];
    assert!(!negative.complete);
    let edited = insert(source, negative, &[]);
    assert!(
        edited.contains("    else {\n        close\n    }\n"),
        "{edited}"
    );
    assert!(parse(&edited).unwrap().slots[1].complete);
}

#[test]
fn malformed_proof_conditionals_are_rejected() {
    for body in [
        "if p {} else if p {}",
        "if p { if p {} }",
        "if p {} else {} else {}",
        "if p {} close true",
        "if p {} use h",
        "if p then true else false",
    ] {
        let source = format!("spec t(p: Bool) {{ show true }}\nproof t {{ {body} }}");
        assert!(parse(&source).is_err(), "{body}");
    }
}
