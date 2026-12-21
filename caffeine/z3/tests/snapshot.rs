#![forbid(unsafe_code)]

#[test]
fn actual_snapshot_and_binding_order() {
    let observed = caffeine_z3::solve(
        "
(set-option :auto-config false)
(set-option :smt.mbqi false)
(set-option :smt.threads 1)
(set-option :rlimit 100000)
(declare-sort A 0)
(declare-fun P (A A) Bool)
(declare-fun Q (A A) Bool)
(declare-const cf_a A)
(declare-const cf_b A)
(assert (forall ((x A) (y A))
  (! (=> (P x y) (Q x y)) :pattern ((P x y)) :qid cf_step)))
(assert (P cf_a cf_b))
(assert (not (Q cf_a cf_b)))
(check-sat-using smt)
",
    )
    .unwrap();
    assert_eq!(observed.output.trim(), "unsat");
    assert!(
        observed
            .assertions
            .iter()
            .any(|item| item.contains(":qid cf_step")
                && item.contains(":pattern")
                && item.contains("(or ")),
        "{:?}",
        observed.assertions
    );
    assert!(
        observed
            .events
            .iter()
            .any(|event| event == "requested (cf_step cf_a cf_b)"),
        "{:?}",
        observed.events
    );
}
