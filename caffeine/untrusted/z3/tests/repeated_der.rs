#![forbid(unsafe_code)]

#[test]
fn equality_elimination_observes_the_quantifier_on_repeated_passes() {
    let observed = caffeine_z3::solve(
        "; caffeine-close
(declare-sort A 0)
(declare-fun P (A A) Bool)
(declare-const a A)
(assert (forall ((x A) (y A))
    (! (or (not (= x a)) (not (= x y)) (P x y)) :qid h)))
(assert (not (P a a)))
",
    )
    .unwrap();
    assert_eq!(observed.output.lines().next(), Some("unsat"));
    assert_eq!(observed.events, ["der (h x a)", "der (h y a)"]);
}
