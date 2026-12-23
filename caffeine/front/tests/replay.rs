#![forbid(unsafe_code)]
use caffeine_front::parser::parse;
use caffeine_kernel::{check, close_cases};

const TWICE: &str = include_str!("../../examples/twice.caf");
const AGREEMENT: &str = include_str!("../../examples/evalAgree.caf");
const LEGACY_AGREEMENT: &str = include_str!("fixtures/eval_agree_induction.caf");

fn reject(source: &str, detail: &str) {
    let doc = parse(source).expect("input should reach the kernel");
    let err = check(&doc.decls, None).unwrap_err();
    assert!(err.message.contains(detail), "{err:?}");
}

#[test]
fn induction_needs_a_datatype_even_for_a_true_goal() {
    reject(
        include_str!("../../examples/negative/opaque.caf"),
        "datatype",
    );
}

#[test]
fn forward_uses_require_a_justified_statement() {
    let later = "spec first() { show false }
proof first {
    use later
    close
}
spec later() { false }
postulate later";
    let doc = parse(later).unwrap();
    assert_eq!(check(&doc.decls, None).unwrap()[0].axioms, ["later"]);
    let cycle = later.replace("use later", "use first");
    assert!(
        check(&parse(&cycle).unwrap().decls, None)
            .unwrap_err()
            .message
            .contains("cycle")
    );
}

#[test]
fn every_explicit_agreement_step_matters() {
    let uses: Vec<_> = AGREEMENT
        .lines()
        .filter(|line| line.trim_start().starts_with("use "))
        .collect();
    assert_eq!(uses.len(), 16);
    assert_eq!(
        uses.iter()
            .filter(|line| line.trim_start().starts_with("use evalAgree("))
            .count(),
        2
    );
    for line in uses {
        let edited = replace_use(line);
        let doc = parse(&edited).unwrap();
        assert!(check(&doc.decls, None).is_err(), "unnecessary step {line}");
    }
}

fn replace_use(line: &str) -> String {
    AGREEMENT.replacen(&format!("{line}\n"), "", 1)
}

#[test]
fn trust_tracks_only_used_facts_and_prints_intermediate_links() {
    let doc = parse(
        "spec unused() { false }
postulate unused
spec premise() { false }
postulate premise
spec one() { show false }
proof one {
    use premise
    close
}
spec two() { show false }
proof two {
    use one
    close
}
spec three() { show false }
proof three {
    use two
    close
}",
    )
    .unwrap();
    let report = check(&doc.decls, Some("three")).unwrap().pop().unwrap();
    assert_eq!(report.direct, ["two"]);
    assert_eq!(report.axioms, ["premise"]);
    assert_eq!(
        report.dependencies,
        [
            "theorem two uses one",
            "theorem one uses premise",
            "axiom premise : false"
        ]
    );
}

#[test]
fn source_is_the_only_authority_for_each_case() {
    for line in ["use step(a)", "use step(f(a))", "h: P(a)", "close"] {
        reject(&TWICE.replace(line, ""), "open goal");
    }
    for (from, to) in [
        (
            "use agree_forward(VarRef(v), s, t, v)",
            "use agree_forward(VarRef(v), s, t, s)",
        ),
        (
            "use free(xb, Binary(o, a, b))",
            "use free(xa, Binary(o, a, b))",
        ),
        ("with xb", "with xa"),
        (
            "use agree_backward(a, s, t) with xa",
            "use free(xa, Binary(o, a, b))\n            use agree_backward(a, s, t) with xa",
        ),
        ("with xa", "with s"),
        (
            "use evalAgree(a, s, t)",
            "use evalAgree(Binary(o, a, b), s, t)",
        ),
        (
            "Numeral(n) {",
            "Numeral(n) {\n            use evalAgree(a, s, t)",
        ),
        ("Numeral(n) {", "Numeral(m) { close }\n        Numeral(n) {"),
    ] {
        rejects_eval_agree_mutation(AGREEMENT, from, to);
    }
}

#[test]
fn legacy_induction_rejects_misnamed_or_out_of_arm_hypotheses() {
    for (from, to) in [
        ("with ih1, ih2", "with ih1"),
        ("Numeral(n) {", "Numeral(n) {\n            use ih1 with xa"),
    ] {
        rejects_eval_agree_mutation(LEGACY_AGREEMENT, from, to);
    }
}

fn rejects_eval_agree_mutation(source: &str, from: &str, to: &str) {
    assert!(source.contains(from));
    let changed = source.replace(from, to);
    let doc = parse(&changed).expect("well-formed rejection case");
    assert!(check(&doc.decls, None).is_err(), "{from} -> {to}");
    assert!(
        !close_cases(&doc.decls, "evalAgree")
            .is_ok_and(|cases| cases.iter().all(|c| c.open.is_none()))
    );
}

#[test]
fn no_cache_or_previous_attempt_changes_a_judgment() {
    let failed = TWICE.replace("step(f(a))", "step(f(f(a)))");
    for (text, expected) in [(TWICE, true), (failed.as_str(), false), (TWICE, true)] {
        let doc = parse(text).unwrap();
        let replay = || check(&doc.decls, None).is_ok();
        let inspect = || close_cases(&doc.decls, "twice").unwrap()[0].open.is_none();
        assert_eq!([replay(), inspect(), inspect(), replay()], [expected; 4]);
    }
}

#[test]
fn a_different_datatype_and_nullary_constructor_replay() {
    let doc = parse(
        "data Nat = Z | S(Nat)
def copy(n: Nat) -> Nat {
    copy(Z) = Z
    copy(S(k)) = S(copy(k))
}
spec identity(n: Nat) {
    show copy(n) = n
}
proof identity {
    induction n {
        Z {
            use copy(Z)
            close
        }
        S(k) with smaller {
            use copy(S(k))
            close
        }
    }
}",
    )
    .unwrap();
    let result = check(&doc.decls, None).unwrap();
    assert_eq!(result[0].statement, "(forall v0: Nat. (copy(v0) = v0))");
    assert!(result[0].axioms.is_empty());
}
