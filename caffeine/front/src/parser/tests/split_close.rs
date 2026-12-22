use super::{insert, parse};
use caffeine_kernel::syntax::{DeclKind, ProofKind};

fn source(kind: &str, zero: &str, tail: &str) -> String {
    format!(
        "data N = Z | S(N)
spec t(n: N) {{ n = n }}
proof t {{
    {kind} n {{
        Z {{{zero}}}
        S(k) {{}}
    }}
{tail}}}
"
    )
}

#[test]
fn outer_close_covers_slots_without_changing_local_closures() {
    for kind in ["match", "induction"] {
        for local in ["", " close "] {
            for outer in ["", "    close\n"] {
                let document = parse(&source(kind, local, outer)).unwrap();
                let DeclKind::Theorem { proof, .. } = &document.decls[1].kind else {
                    panic!("expected proof");
                };
                let (has_outer, arms) = match &proof.kind {
                    ProofKind::Match { close, cases, .. } if kind == "match" => (close, cases),
                    ProofKind::Induction { close, cases, .. } if kind == "induction" => {
                        (close, cases)
                    }
                    _ => panic!("expected a split"),
                };
                assert_eq!(*has_outer, !outer.is_empty());
                let [base, step] = arms.as_slice() else {
                    panic!("expected two constructor arms");
                };
                assert!(
                    matches!(base.proof.kind, ProofKind::Close { complete, .. } if complete != local.is_empty())
                );
                assert!(matches!(
                    step.proof.kind,
                    ProofKind::Close {
                        complete: false,
                        ..
                    }
                ));
                let [base, step] = document.slots.as_slice() else {
                    panic!("expected slots for the arms only");
                };
                assert_eq!(base.complete, !local.is_empty() || *has_outer);
                assert_eq!(step.complete, *has_outer);
            }
        }
    }
}

#[test]
fn the_parent_becomes_closed_only_after_the_shared_token() {
    let source = source("match", "", "    close // shared\n");
    let document = parse(&source).unwrap();
    let close = source.find("close // shared").unwrap();
    let split_end = source.find("}\n    close").unwrap() + 1;
    let at_arm = document.point_at(source.find("S(k)").unwrap()).unwrap();
    assert_eq!(at_arm.path, [1]);
    assert!(!at_arm.after_split);
    assert!(!at_arm.closed);
    for offset in [split_end, close, close + 3] {
        let point = document.point_at(offset).unwrap();
        assert!(point.path.is_empty());
        assert!(point.after_split);
        assert!(!point.closed);
        assert_eq!(point.lines, 0);
    }
    assert_eq!(document.point_at(close).unwrap().span, close..close + 5);
    let after = document.point_at(close + 5).unwrap();
    assert!(after.after_split);
    assert!(after.closed);
}

#[test]
fn insertion_into_an_empty_covered_arm_keeps_indent_and_uses_the_shared_close() {
    let source = source("induction", "", "    close\n");
    let document = parse(&source).unwrap();
    let step = &document.slots[1];
    let edited = insert(&source, step, &["use ih1".into()]);
    assert_eq!(
        edited,
        source.replace("S(k) {}", "S(k) {\n            use ih1\n        }")
    );
    let reloaded = parse(&edited).unwrap();
    assert!(reloaded.slots[1].complete);
    assert_eq!(edited.matches("close").count(), 1);
}

#[test]
fn the_shared_closure_accepts_no_target_or_trailing_steps() {
    for tail in [
        "    close true\n",
        "    close\n        true\n",
        "    close\n    use h\n",
        "    close\n    close\n",
        "    use h\n",
    ] {
        assert!(parse(&source("match", " close ", tail)).is_err(), "{tail}");
    }
}
