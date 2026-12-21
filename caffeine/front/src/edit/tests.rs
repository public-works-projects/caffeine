use super::*;
use crate::parse;
use caffeine_kernel::syntax::{Expr, Hint};

const HINTED_THEOREM: &str = "sort Θ // 🙂
theorem t(x: Θ) {
    show P(x)
    search { trigger step(x) on P(x) use step, other } auto // untouched
}
sort Next
";

#[test]
fn replaces_theorem_hole_and_preserves_utf8_and_trivia() {
    let source = HINTED_THEOREM;
    let declarations = parse(source).unwrap();
    let DeclKind::Theorem { proof, .. } = &declarations[1].kind else {
        panic!("expected theorem");
    };
    let ProofKind::Auto { start, end, hints } = &proof.kind else {
        panic!("expected auto");
    };
    assert_eq!(
        &source[*start..*end],
        "search { trigger step(x) on P(x) use step, other } auto"
    );
    assert_eq!(
        hints,
        &[
            Hint::Trigger {
                lemma: "step".into(),
                params: vec!["x".into()],
                pattern: Expr::App("P".into(), vec![Expr::Name("x".into())]),
            },
            Hint::Use("step".into()),
            Hint::Use("other".into()),
        ]
    );
    let filled = fill(
        source,
        &declarations,
        "t",
        &[(None, " // leading\nstep(x) // trailing".into())],
    )
    .unwrap();
    let expected = format!(
        "{}proof {{ exact step(x) }}{}",
        &source[..*start],
        &source[*end..]
    );
    assert_eq!(filled, expected);
}

const INDUCTION: &str = "data E = Leaf | Fork(E, E) | Twig
theorem branches(e: E) {
    show f(e) = f(e)
    proof {
        induction e {
            Leaf => auto
            Fork(l,r) with left,right => search { use lemma } auto
            Twig => refl
        }
    }
}
theorem sibling(e: E) { show P(e) auto }
";

#[test]
fn fills_case_slots_in_source_order_and_keeps_sibling_proofs() {
    let declarations = parse(INDUCTION).unwrap();
    let filled = fill(
        INDUCTION,
        &declarations,
        "branches",
        &[
            (Some("Fork".into()), "lemma(l)(left)".into()),
            (Some("Leaf".into()), "refl".into()),
        ],
    )
    .unwrap();
    let expected = INDUCTION
        .replace("Leaf => auto", "Leaf => exact refl")
        .replace("search { use lemma } auto", "exact lemma(l)(left)");
    assert_eq!(filled, expected);
}

#[test]
fn rejects_auto_in_partial_proofs_and_incomplete_search_hints() {
    for source in [
        "theorem t(x: A) { show P(x) proof { exact lemma(auto) } }",
        "theorem t(x: A) { show P(x) proof { have h = auto exact h } }",
        "theorem t(x: A) { show P(x) proof { have h = lemma induction x { Leaf => auto } } }",
        "theorem t(x: A) { show P(x) search { use first, } auto }",
        "theorem t(x: A) { show P(x) search { trigger step(x) P(x) } auto }",
        "theorem t(x: A) { show P(x) search { use first } proof { exact first } }",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
}

#[test]
fn rejects_misdirected_and_duplicate_edits() {
    let declarations = parse(INDUCTION).unwrap();
    for (selected, edits, expected) in [
        (
            "branches",
            vec![(Some("Twig".into()), "refl".into())],
            "expected an `auto`",
        ),
        (
            "branches",
            vec![(Some("Missing".into()), "refl".into())],
            "unknown induction case",
        ),
        (
            "branches",
            vec![(None, "refl".into())],
            "expected an `auto`",
        ),
        (
            "branches",
            vec![
                (Some("Leaf".into()), "refl".into()),
                (Some("Leaf".into()), "refl".into()),
            ],
            "more than one replacement",
        ),
    ] {
        let error = fill(INDUCTION, &declarations, selected, &edits).unwrap_err();
        assert!(error.message.contains(expected), "{}", error.message);
    }
}

#[test]
fn rejects_malformed_proofs_and_stale_declarations() {
    let declarations = parse(INDUCTION).unwrap();
    for replacement in ["refl } } sort Intruder", "refl exact other", "auto"] {
        let replacements = [(None, replacement.into())];
        let error = fill(INDUCTION, &declarations, "sibling", &replacements).unwrap_err();
        assert!(error.message.contains("invalid replacement proof"));
    }
    let changed = INDUCTION.replace("P(e) auto", "Q(e) auto");
    let error = fill(&changed, &declarations, "sibling", &[(None, "refl".into())]).unwrap_err();
    assert!(error.message.contains("no longer match"));
}

#[test]
fn whole_file_comparison_catches_a_structurally_valid_appended_declaration() {
    let source = "sort A\ntheorem t(a: A) { show a = a auto }\n";
    let expected = parse(source).unwrap();
    let error = apply_and_reparse(
        source,
        expected,
        vec![Edit {
            span: source.len()..source.len(),
            text: "sort Added".into(),
        }],
        SOURCE_START,
    )
    .unwrap_err();
    assert!(error.message.contains("invalid proof slot"));

    let span = source.find("auto").unwrap()..source.len();
    let error = apply_and_reparse(
        source,
        parse(&source.replace("auto", "proof { exact refl }")).unwrap(),
        vec![Edit {
            span,
            text: "proof { exact refl } }\nsort Added\n".into(),
        }],
        SOURCE_START,
    )
    .unwrap_err();
    assert!(error.message.contains("changed source structure"));
}

const SCAFFOLD_INPUT: &str = "sort Num
data E = Leaf | Lit(Num) | Fork(E, E)
theorem t(e: E, field1: Num) requires ih1: P(e), h: Q(e) {
    show f(e) = f(e)
    auto
}
theorem sibling(e: E) { show P(e) search { use lemma } auto }
";

#[test]
fn builds_induction_scaffold_with_fresh_names_then_fills_it() {
    let source = SCAFFOLD_INPUT;
    let declarations = parse(source).unwrap();
    let scaffolded = scaffold(source, &declarations, "t", "e").unwrap();
    assert!(scaffolded.contains("induction e generalizing ih1, h"));
    assert!(scaffolded.contains("Leaf => auto"));
    assert!(scaffolded.contains("Lit(field2) => auto"));
    assert!(scaffolded.contains("Fork(field3, field4) with ih2, ih3 => auto"));
    assert!(
        scaffolded.ends_with("theorem sibling(e: E) { show P(e) search { use lemma } auto }\n")
    );
    let declarations = parse(&scaffolded).unwrap();
    let replacements = ["Leaf", "Lit", "Fork"].map(|name| (Some(name.into()), "refl".into()));
    let filled = fill(&scaffolded, &declarations, "t", &replacements).unwrap();
    assert_eq!(filled.matches("=> exact refl").count(), 3);
    assert!(
        scaffold(source, &parse(source).unwrap(), "t", "field1")
            .unwrap_err()
            .message
            .contains("not a declared datatype")
    );
    assert!(
        scaffold(source, &parse(source).unwrap(), "t", "missing")
            .unwrap_err()
            .message
            .contains("not a theorem parameter")
    );
    assert!(
        scaffold(source, &parse(source).unwrap(), "sibling", "e")
            .unwrap_err()
            .message
            .contains("unhinted theorem hole")
    );
}
