#![forbid(unsafe_code)]

#[test]
fn equality_elimination_reports_a_closed_goal() {
    let observed = caffeine_z3::solve(
        "; caffeine-close
(declare-sort A 0)
(declare-fun P (A) Bool)
(declare-const a A)
(assert (forall ((x A)) (! (=> (= x a) (P x)) :qid h)))
(assert (not (P a)))
",
    )
    .unwrap();
    assert_eq!(observed.output.lines().next(), Some("unsat"));
    assert_eq!(observed.events, ["der (h x a)"]);
    let [parsed, asserted, _] = observed.assertions.as_slice() else {
        panic!("expected three snapshots, got {:?}", observed.assertions);
    };
    assert!(parsed.starts_with("[[\"forall\""), "{parsed}");
    assert!(asserted.starts_with("[[\"app\",\"P\""), "{asserted}");
}
