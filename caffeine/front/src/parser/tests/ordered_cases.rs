use super::{insert, parse};
use caffeine_kernel::syntax::{BranchTest, DeclKind, ProofKind, ProofLine};

const SOURCE: &str = "spec t(x: Int) { show x = x }
proof t {
    allow shared
    use ready(x)
    close x = x
    cases {
        x < 0 {
            close x = x
        }
        if x = 0 then
            true else false {
            .
            allow local
            close x = x
            close
        }
        _ {}
    }
    close
}
";

#[test]
fn cases_preserve_guard_order_and_scope_local_checks() {
    let document = parse(SOURCE).unwrap();
    let declaration = document.decls.iter().find(|decl| decl.name == "t").unwrap();
    let DeclKind::Theorem { proof, .. } = &declaration.kind else {
        panic!("expected proof");
    };
    let ProofKind::Guarded {
        prefix,
        test: BranchTest::Cases(tests),
        arms,
        close: true,
    } = &proof.kind
    else {
        panic!("expected ordered cases and shared close");
    };
    assert_eq!((tests.len(), arms.len()), (2, 3));
    assert!(matches!(
        prefix.as_slice(),
        [ProofLine::Use(_), ProofLine::Check { .. }]
    ));
    assert!(
        matches!(&arms[0].proof.kind, ProofKind::Close { lines, complete: false }
        if matches!(lines.as_slice(), [ProofLine::Check { .. }]))
    );
    assert!(
        matches!(&arms[1].proof.kind, ProofKind::Close { lines, complete: true }
        if matches!(lines.as_slice(), [ProofLine::Check { .. }]))
    );
    assert!(
        matches!(&arms[2].proof.kind, ProofKind::Close { lines, complete: false } if lines.is_empty())
    );
    let slots: Vec<_> = document
        .slots
        .iter()
        .map(|slot| {
            let offers = slot
                .allows
                .iter()
                .map(|(_, name)| name.as_str())
                .collect::<Vec<_>>();
            (slot.case.as_deref(), slot.check, offers)
        })
        .collect();
    assert_eq!(
        slots,
        [
            (None, Some(0), vec!["shared"]),
            (Some("case 1"), Some(0), vec!["shared"]),
            (Some("case 1"), None, vec!["shared"]),
            (Some("case 2"), Some(0), vec!["local"]),
            (Some("case 2"), None, vec!["local"]),
            (Some("_"), None, vec!["shared"]),
        ]
    );
    assert!(document.slots.iter().all(|slot| slot.complete));
}

#[test]
fn cursor_and_provenance_ranges_select_the_written_arm() {
    let document = parse(SOURCE).unwrap();
    for (index, expected) in ["x < 0", "if x = 0 then\n            true else false", "_"]
        .into_iter()
        .enumerate()
    {
        let header = document.arm_span("t", &[index]).unwrap();
        assert_eq!(&SOURCE[header.clone()], expected);
        let point = document.point_at(header.end - 1).unwrap();
        assert_eq!(point.path, [index]);
        assert_eq!(point.lines, 0);
        assert_eq!(point.span, header.clone());
        assert_eq!(point.allows[0].0, "shared");
        assert_eq!(
            document.guard_span("t", index),
            (index < 2).then_some(header)
        );
    }
    let fallback = document.slots.last().unwrap();
    let edited = insert(SOURCE, fallback, &["use ready(x)".into()]);
    assert_eq!(
        edited,
        SOURCE.replace("_ {}", "_ {\n            use ready(x)\n        }")
    );
    assert_eq!(
        parse(&edited)
            .unwrap()
            .slots
            .last()
            .unwrap()
            .case
            .as_deref(),
        Some("_")
    );
}

#[test]
fn ordered_cases_require_one_last_default_after_a_guard() {
    for (arms, phrase, remaining) in [
        ("", "at least one guard", "}"),
        ("_ {}", "at least one guard", "_ {}"),
        ("p {}", "final `_` default", "}"),
        ("p {} _ {} _ {}", "repeated `_`", "_ {}"),
        ("p {} _ {} p {}", "must be last", "p {}"),
    ] {
        let source = format!("spec t(p: Bool) {{ show true }}\nproof t {{ cases {{ {arms} }} }}");
        let error = parse(&source).unwrap_err();
        assert!(error.message.contains(phrase), "{error:?}");
        assert_eq!(error.pos.line, 2);
        let line = source.lines().nth(1).unwrap();
        assert!(
            line[error.pos.column - 1..].starts_with(remaining),
            "{error:?}"
        );
    }
}

#[test]
fn duplicate_guards_are_left_for_replay_diagnostics() {
    let source = "spec t(p: Bool) { show true }\nproof t { cases { p {} p {} _ {} } }";
    let document = parse(source).unwrap();
    assert_eq!(document.slots.len(), 3);
    assert!(document.slots.iter().all(|slot| !slot.complete));
}

#[test]
fn inline_or_outdented_steps_are_not_continued_by_edits() {
    for body in [
        "allow first",
        "use h",
        ".",
        "close true",
        "\n            use h\n        allow first",
    ] {
        let source = format!(
            "spec demo {{ true }}\nproof demo {{\n    cases {{\n        true {{ {body} }}\n        _ {{ }}\n    }}\n    close\n}}"
        );
        let doc = parse(&source).unwrap();
        let slot = doc
            .slots
            .iter()
            .find(|s| s.case.as_deref() == Some("case 1") && s.check.is_none())
            .unwrap();
        let updated = insert(&source, slot, &["use first".into()]);
        assert!(updated.contains("\n        use first\n"), "{updated}");
        parse(&updated).unwrap();
    }
}
