#![forbid(unsafe_code)]
use caffeine_front::v1::parse;
use caffeine_kernel::{check, close_cases};

const TWICE: &str = include_str!("../../examples/v1/twice.caf");
const AGREEMENT: &str = include_str!("../../examples/v1/evalAgree.caf");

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
fn cannot_use_the_conclusion_itself_or_a_future_fact() {
    for name in ["circular", "later"] {
        reject(
            &format!(
                "theorem circular() {{\n    show false\n    use {name}\n    close\n}}\nrule later() {{ false }}"
            ),
            "unknown fact",
        );
    }
}

#[test]
fn trust_tracks_only_used_facts_and_prints_intermediate_links() {
    let doc = parse(
        "rule unused() { false }
rule premise() { false }
theorem one() {
    show false
    use premise
    close
}
theorem two() {
    show false
    use one
    close
}
theorem three() {
    show false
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
        ("use h(v)", ""),
        ("use h(xb)", "use h(xa)"),
        ("use h(xa)", ""),
        ("with xb", "with xa"),
        ("use ih1 with xa", "use h(xa)\n            use ih1 with xa"),
        ("use h(v)", "use h(s)"),
        ("use h(v)", "use h(xa)"),
        ("use ih1 with xa", "use ih1 with s"),
        ("with ih1, ih2", "with ih1"),
        ("Numeral(n) {", "Numeral(n) {\n            use ih1 with xa"),
        ("Numeral(n) {", "Numeral(m) { close }\n        Numeral(n) {"),
    ] {
        assert!(AGREEMENT.contains(from));
        let changed = AGREEMENT.replace(from, to);
        let doc = parse(&changed).expect("well-formed rejection case");
        assert!(check(&doc.decls, None).is_err(), "{from} -> {to}");
        assert!(
            !close_cases(&doc.decls, "evalAgree")
                .is_ok_and(|cases| cases.iter().all(|c| c.open.is_none()))
        );
    }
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
theorem identity(n: Nat) {
    show copy(n) = n
    induction n {
        Z { close }
        S(k) with smaller { close }
    }
}",
    )
    .unwrap();
    let result = check(&doc.decls, None).unwrap();
    assert_eq!(result[0].statement, "(forall v0: Nat. (copy(v0) = v0))");
    assert!(result[0].axioms.is_empty());
}
