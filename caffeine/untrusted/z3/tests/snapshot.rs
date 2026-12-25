#![forbid(unsafe_code)]

#[test]
fn actual_snapshot_and_binding_order() {
    let observed = caffeine_z3::solve(
        "; caffeine-close
; rlimit 100000
(declare-sort A 0)
(declare-fun P (A A) Bool)
(declare-fun Q (A A) Bool)
(declare-const cf_a A)
(declare-const cf_b A)
(assert (forall ((x A) (y A))
  (! (=> (P x y) (Q x y)) :pattern ((P x y)) :qid cf_step)))
(assert (P cf_a cf_b))
(assert (not (Q cf_a cf_b)))
",
    )
    .unwrap();
    assert_eq!(observed.output.lines().next(), Some("unsat"));
    let [parsed, asserted, returned] = observed.assertions.as_slice() else {
        panic!("expected three snapshots, got {:?}", observed.assertions);
    };
    for stage in [parsed, asserted, returned] {
        assert!(stage.starts_with("[[\"forall\""), "{stage}");
        assert!(stage.contains("\"qid\":\"cf_step\""), "{stage}");
        assert!(stage.contains("\"patterns\":[[[\"app\",\"P\""), "{stage}");
    }
    assert!(
        parsed.contains("\"app\",\"=>\"") && asserted.contains("\"app\",\"or\""),
        "{parsed}\n{asserted}"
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
