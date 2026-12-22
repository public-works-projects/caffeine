use super::display;

const BOX_RANKS: &str = r#"
[
    ["app","p",49167,"Bool",[["app","seed",49167,{"sort":"Box","args":["U"]},[]]]],
    ["app","not",265,"Bool",[["app","p",49167,"Bool",[["app","seed",49167,{"sort":"Box","args":["V"]},[]]]]]],
    {"datatypes":[],"schemes":[
        ["p",[{"sort":"Box","args":[{"var":"A"}]}],"Bool"],
        ["seed",[],{"sort":"Box","args":[{"var":"A"}]}]
    ]}
]
"#;

#[test]
fn observed_overloads_keep_their_full_concrete_ranks() {
    let view = display(BOX_RANKS).unwrap().unwrap();
    for fragment in [
        "sort Box[_]",
        "sort U",
        "sort V",
        "scheme constant seed: Box[?A]",
        "constant seed: Box[U]",
        "constant seed: Box[V]",
        "\nspec {\n",
        "p[(Box[U]) -> Bool]((seed: Box[U]))",
        "not p[(Box[V]) -> Bool]((seed: Box[V]))",
    ] {
        assert!(view.contains(fragment), "{fragment}\n{view}");
    }
}

const LIST: &str = r##"
[
    ["forall", [["t",{"datatype":"Lst","args":["Int"]}]],
      ["app","P",49167,"Bool",[
        ["app","cons",2048,{"datatype":"Lst","args":["Int"]},[
          ["app","5",512,"Int",[]],
          ["var",0,{"datatype":"Lst","args":["Int"]}]
        ]]
      ]],
      {"qid":{"int":17},"skid":"#17","weight":4,
       "patterns":[[["app","P",49167,"Bool",[["var",0,{"datatype":"Lst","args":["Int"]}]]]],[]],
       "no_patterns":[["var",0,{"datatype":"Lst","args":["Int"]}]]}
    ],
    {"datatypes":[["Lst",[["nil",[]],["cons",[["head",{"var":"T"}],
      ["tail",{"datatype":"Lst","args":[{"var":"T"}]}]]]],["T"]]]}
]
"##;

#[test]
fn concrete_datatype_and_quantifier_metadata_get_typed_display() {
    let view = display(LIST).unwrap().unwrap();
    for fragment in [
        "data Lst[?T] = nil | cons(head: ?T, tail: Lst[?T])",
        "constructor cons(Int, Lst[Int]) -> Lst[Int]",
        "cons[(Int, Lst[Int]) -> Lst[Int]](5, t)",
        r##"forall t: Lst[Int] @qid(#17) @skid("#17") @weight(4)"##,
        "@trigger(P[(Lst[Int]) -> Bool](t)) @trigger() @no_pattern(t)",
    ] {
        assert!(view.contains(fragment), "{fragment}\n{view}");
    }
}

#[test]
fn malformed_parametric_nodes_fail_closed() {
    let unbound = LIST.replacen(r#"["var",0,"#, r#"["var",1,"#, 1);
    assert!(
        display(&unbound)
            .unwrap_err()
            .contains("unbound snapshot variable")
    );
    let mismatch = LIST.replacen(
        r#"["var",0,{"datatype":"Lst","args":["Int"]}]"#,
        r#"["var",0,"Int"]"#,
        1,
    );
    assert!(
        display(&mismatch)
            .unwrap_err()
            .contains("sort does not match")
    );
    let wrong_arity = LIST.replace(r#"["T"]]]"#, r#"["T","S"]]]"#);
    assert!(
        display(&wrong_arity)
            .unwrap_err()
            .contains("wrong sort argument count")
    );
    let missing_scheme = BOX_RANKS.replace(
        r#"["seed",[],{"sort":"Box","args":[{"var":"A"}]}]"#,
        r#"["seed",[]]"#,
    );
    assert!(
        display(&missing_scheme)
            .unwrap_err()
            .contains("invalid snapshot scheme")
    );
}

#[test]
fn monomorphic_captures_use_the_existing_reader() {
    assert_eq!(display(r#"[["app","true",256,"Bool",[]]]"#).unwrap(), None);
    assert!(display(r#"[["app","true",256,"Int",[]]]"#).is_err());
    assert!(display(r#"{"var":"A"}"#).is_err());
}
