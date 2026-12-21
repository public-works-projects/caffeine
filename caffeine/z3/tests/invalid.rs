#![forbid(unsafe_code)]

#[test]
fn malformed_query_does_not_terminate_process_and_worker_cannot_reuse_context() {
    assert!(caffeine_z3::solve("; caffeine-close\n(bad-solver-command").is_err());
    assert_eq!(
        caffeine_z3::solve("; caffeine-close\n").err().as_deref(),
        Some("Z3 worker already used")
    );
}
