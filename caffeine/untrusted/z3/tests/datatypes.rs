#![forbid(unsafe_code)]

#[test]
fn native_datatypes_close_and_capture_mutual_references() {
    let observed = caffeine_z3::solve(
        "; caffeine-close
(declare-datatypes ((Tree 0) (Forest 0) (Bud 0))
    (((leaf) (node (children Forest))) ((empty) (more (head Tree) (tail Forest) (bud Bud))) ((tip))))
(declare-const f Forest)
(assert ((_ is more) f))
(assert (= (head f) leaf))
(assert (= leaf (node empty)))
",
    )
    .unwrap();
    assert_eq!(observed.output.lines().next(), Some("unsat"));
    let [parsed, _, _] = observed.assertions.as_slice() else {
        panic!("expected three snapshots");
    };
    assert!(
        parsed.contains("[\"app\",\"more\",2050,\"Bool\""),
        "{parsed}"
    );
    assert!(
        parsed.contains(r#"["app","head",2051,{"datatype":"Tree"}"#),
        "{parsed}"
    );
    assert!(
        parsed.contains(r#"["app","leaf",2048,{"datatype":"Tree"},[]]"#),
        "{parsed}"
    );
    assert!(
        parsed.contains(r#"["Tree",[["leaf",[]],["node",[["children",{"datatype":"Forest"}]]]]]"#),
        "{parsed}"
    );
    assert!(parsed.contains(r#"["Forest",[["empty",[]],["more",[["head",{"datatype":"Tree"}],["tail",{"datatype":"Forest"}],["bud",{"datatype":"Bud"}]]]]]"#), "{parsed}");
    assert!(parsed.contains(r#"["Bud",[["tip",[]]]]"#), "{parsed}");
}
