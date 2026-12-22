#![forbid(unsafe_code)]

// Erasing the arguments of Box would turn this satisfiable input into
// a contradiction in the copied query.
#[test]
fn snapshots_must_not_erase_distinct_sort_instances() {
    let result = caffeine_z3::solve(
        "; caffeine-close
(declare-sort U 0)
(declare-sort V 0)
(declare-sort Box 1)
(declare-type-var A)
(declare-const seed (Box A))
(declare-fun p ((Box A)) Bool)
(assert (p (as seed (Box U))))
(assert (not (p (as seed (Box V)))))
",
    );
    assert_eq!(
        result.err().as_deref(),
        Some("snapshot cannot yet preserve sort parameters")
    );
}
