use super::*;

fn capture() -> Value {
    let tree = json!({"datatype": "Tree"});
    let forest = json!({"datatype": "Forest"});
    let f = json!(["app", "f", 49167, forest, []]);
    json!([
        ["app", "more", 2050, "Bool", [f]],
        ["app", "=", 258, "Bool", [
            ["app", "head", 2051, tree, [f]],
            ["app", "leaf", 2048, tree, []],
        ]],
        {"datatypes": [
            ["Tree", [["leaf", []], ["node", [["children", forest]]]]],
            ["Forest", [["empty", []], ["more", [["head", tree], ["tail", forest]]]]],
        ]},
    ])
}

#[test]
fn ordered_datatypes_reopen_with_native_selectors_and_indexed_testers() {
    let raw = capture().to_string();
    let source = render(&raw).unwrap();
    verify(&raw).unwrap();
    assert!(
        source.contains("data Forest = empty | more(head: Tree, tail: Forest)"),
        "{source}"
    );
    assert!(
        source.contains("data Tree = leaf | node(children: Forest)"),
        "{source}"
    );
    let script = reopen(&source).unwrap();
    assert_eq!(
        script,
        concat!(
            "(declare-datatypes ((Forest 0) (Tree 0)) (((empty) (more (head Tree) (tail Forest))) ((leaf) (node (children Forest)))))\n",
            "(declare-fun f () Forest)\n",
            "(assert ((_ is more) f))\n",
            "(assert (= (head f) leaf))\n",
        )
    );
}

#[test]
fn malformed_metadata_cannot_downgrade_datatypes_to_opaque_sorts() {
    let mut missing = capture();
    missing.as_array_mut().unwrap().pop();
    let mut wrong_kind = capture();
    wrong_kind[1][4][0][2] = json!(49167);
    let mut missing_field_type = capture();
    missing_field_type[2]["datatypes"]
        .as_array_mut()
        .unwrap()
        .pop();
    for raw in [missing, wrong_kind, missing_field_type] {
        assert!(render(&raw.to_string()).is_err(), "{raw}");
    }
}

#[test]
fn copied_dependent_datatypes_appear_after_their_field_types() {
    let raw = json!([
        ["app", "P", 49167, "Bool", [["app", "x", 49167, {"datatype": "Box"}, []]]],
        {"datatypes": [
            ["Box", [["pack", [["inside", {"datatype": "Inner"}]]]]],
            ["Inner", [["mk", [["value", "Element"]]]]],
        ]},
    ])
    .to_string();
    let text = render(&raw).unwrap();
    verify(&raw).unwrap();
    assert!(
        text.starts_with(
            "sort Element\ndata Inner = mk(value: Element)\ndata Box = pack(inside: Inner)\n"
        ),
        "{text}"
    );
}
