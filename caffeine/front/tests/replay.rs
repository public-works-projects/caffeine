#![forbid(unsafe_code)]

use caffeine_front::parse;
use caffeine_kernel::check;

fn reject(source: &str, detail: &str) {
    let decls = parse(source).expect("the input should parse before the kernel rejects it");
    let err = check(&decls, None).unwrap_err();
    assert!(err.message.contains(detail), "{err:?}");
}

#[test]
fn negative_example_rejects_the_rule_even_for_a_true_goal() {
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
                "theorem circular() {{ show false proof {{ exact {name} }} }} axiom later() {{ false }}"
            ),
            "unknown proof",
        );
    }
}

#[test]
fn trust_tracks_only_used_facts_and_prints_intermediate_links() {
    let decls = parse(
        "
        axiom unused() { false }
        axiom premise() { false }
        theorem one() { show false proof { have redHerring = unused exact premise } }
        theorem two() { show false proof { exact one } }
        theorem three() { show false proof { exact two } }
    ",
    )
    .unwrap();
    let report = check(&decls, Some("three")).unwrap().pop().unwrap();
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
fn check_generalization_case_scope_and_fixed_arguments() {
    let source = include_str!("../../examples/agreement.caf");
    for (from, to, error) in [
        ("generalizing h", "", "depends on 'e'"),
        (
            "Numeral(n) => refl",
            "Numeral(n) => exact left",
            "unknown proof 'left'",
        ),
        (
            "Numeral(n) => refl",
            "Numeral(n) => refl Numeral(m) => refl",
            "duplicate case",
        ),
        (
            "with left, right",
            "with left",
            "expected 2 induction hypotheses",
        ),
        ("congr applyOp(o,", "congr applyOp(s,", "expected"),
        ("orRight(hx)", "orLeft(hx)", "expected"),
    ] {
        assert!(source.contains(from));
        reject(&source.replace(from, to), error);
    }
}

#[test]
fn a_different_datatype_and_nullary_constructor_replay() {
    let decls = parse(
        "
        data Nat = Z | S(Nat)
        def copy(n: Nat) -> Nat { copy(Z) = Z copy(S(k)) = S(copy(k)) }
        theorem identity(n: Nat) {
            show copy(n) = n
            proof {
                induction n {
                    Z => refl
                    S(k) with smaller => exact congr S(_)(smaller)
                }
            }
        }
    ",
    )
    .unwrap();
    let result = check(&decls, None).unwrap();
    assert_eq!(result[0].statement, "(forall v0: Nat. (copy(v0) = v0))");
    assert!(result[0].axioms.is_empty());
}
