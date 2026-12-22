#![forbid(unsafe_code)]

// Erasing the arguments of Box would turn this satisfiable input into
// a contradiction in the copied query.
#[test]
fn snapshots_must_not_erase_distinct_sort_instances() {
    let observed = caffeine_z3::solve(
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
    )
    .unwrap();
    assert_eq!(observed.output.lines().next(), Some("sat"));
    assert_eq!(observed.assertions.len(), 3);
    for snapshot in observed.assertions {
        for argument in ["U", "V"] {
            let application = format!(r#"{{"sort":"Box","args":["{argument}"]}}"#);
            assert!(snapshot.contains(&application), "{snapshot}");
        }
        assert!(
            snapshot.contains(r#""schemes":[["p",[{"sort":"Box","args":[{"var":"A"}]}],"Bool"]"#)
        );
    }
}
