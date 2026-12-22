#![forbid(unsafe_code)]

#[test]
fn emits_weighted_terms_for_a_classic_linear_conflict() {
    let observed = caffeine_z3::solve(
        "; caffeine-close
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (>= (+ x (* -2 y)) 2))
(assert (>= y (+ (* 3 z) 2)))
(assert (not (>= (+ x (* -6 z)) 6)))
",
    )
    .unwrap();
    assert_eq!(observed.output.lines().next(), Some("unsat"));
    assert_eq!(observed.assertions.len(), 3);
    let event = observed
        .events
        .iter()
        .find(|event| event.starts_with("arithmetic "))
        .expect("linear conflict observation");
    assert!(event.starts_with(r#"arithmetic {"kind":"linear_conflict","rows":["#));
    assert!(event.contains(r#""coefficient":"2""#), "{event}");
    assert!(
        event.contains(r#""negated":false,"assertion":0"#),
        "{event}"
    );
    assert!(event.contains(r#""negated":true,"assertion":2"#), "{event}");
    assert_eq!(event.matches(r#""assertion":"#).count(), 2, "{event}");
    for variable in ["x", "y", "z"] {
        let term = format!(r#"["app","{variable}",49167,"Int",[]]"#);
        assert!(event.contains(&term), "{event}");
    }
}
