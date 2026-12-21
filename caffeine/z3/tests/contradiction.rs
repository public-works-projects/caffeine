#![forbid(unsafe_code)]

#[test]
fn preprocessing_reports_a_closed_goal() {
    let observed = caffeine_z3::solve(
        "
(set-option :auto-config false)
(declare-sort A 0)
(declare-const x A)
(declare-const y A)
(assert (= x y))
(assert (not (= x y)))
(check-sat-using smt)
",
    )
    .unwrap();
    assert_eq!(observed.output.trim(), "unsat");
    assert!(
        observed
            .events
            .iter()
            .any(|event| event.starts_with("snapshot (inconsistent ")),
        "{:?}",
        observed.events
    );
    assert!(
        observed
            .assertions
            .iter()
            .any(|assertion| assertion == "false")
    );
}
