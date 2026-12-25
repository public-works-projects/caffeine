#![forbid(unsafe_code)]

#[test]
fn optional_events_cannot_crowd_out_the_returned_snapshot() {
    // A long identifier fills the byte budget before the event-count limit.
    let name = "pair".repeat(256);
    let script = format!(
        "; caffeine-close
; rlimit 30000
(declare-sort A 0)
(declare-fun g (A A) A)
(declare-fun P (A) Bool)
(declare-const a A)
(assert (forall ((x A) (y A))
    (! (=> (and (P x) (P y)) (P (g x y))) :pattern ((P x) (P y)) :qid {name})))
(assert (P a))
"
    );
    let observed = caffeine_z3::solve(&script).unwrap();
    assert_eq!(observed.output.lines().next(), Some("unknown"));
    assert_eq!(observed.assertions.len(), 3);
    assert!(observed.assertions[2].contains(&name));
    let (marker, trace) = observed.events.split_last().unwrap();
    assert_eq!(marker, "truncated (observation_limit)");
    assert!(!trace.is_empty() && trace.len() < 8192);
    let size: usize = observed
        .assertions
        .iter()
        .chain(trace)
        .map(String::len)
        .sum();
    assert!(size <= 4 * 1024 * 1024);
}
