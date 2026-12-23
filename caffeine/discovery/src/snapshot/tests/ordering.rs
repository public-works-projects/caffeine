use super::*;

#[test]
fn raw_ordering_declarations_and_binders_reopen_with_their_exact_ranks() {
    let ty = json!({"datatype":"Ordering"});
    let value = node("compare", "Int", vec![node("1", "Int", vec![])]);
    let raw = json!([
        ["app","=",258,"Bool",[value,node("2", "Int", vec![])]],
        ["forall",[["compare",ty]],
            ["app","=",258,"Bool",[["var",0,ty],["app","Less",2048,ty,[]]]],
            {"qid":"compare","skid":null,"weight":1,"patterns":[],"no_patterns":[]}],
        {"datatypes":[["Ordering",[["Less",[]],["Equal",[]],["Greater",[]]]]]}
    ]);
    let text = run(raw);
    for original in ["Ordering", "Less", "Equal", "Greater", "compare"] {
        let alias = escaped_symbol(original);
        assert!(text.contains(&alias), "{original}\n{text}");
        assert!(
            aliases(&text)
                .unwrap()
                .contains(&format!("{alias} represents {original:?}"))
        );
        assert!(
            reopen(&text.replace(&alias, original)).is_err(),
            "{original}\n{text}"
        );
    }
    assert_eq!(
        reopen(&text).unwrap(),
        concat!(
            "(declare-datatypes ((Ordering 0)) (((Less) (Equal) (Greater))))\n",
            "(declare-fun compare (Int) Int)\n",
            "(assert (= (compare 1) 2))\n",
            "(assert (forall ((compare Ordering)) (! (= compare Less) :qid compare)))\n",
        )
    );
}

#[test]
fn a_raw_alias_like_symbol_does_not_collapse_with_a_builtin_spelling() {
    let alias = escaped_symbol("compare");
    let raw = json!([logic("=", vec![constant("compare"), constant(&alias)])]);
    let text = run(raw);
    assert!(
        text.contains(&format!("{alias} = {}", escaped_symbol(&alias))),
        "{text}"
    );
    assert!(
        reopen(&text)
            .unwrap()
            .contains(&format!("(assert (= compare {alias}))"))
    );
}

#[test]
fn a_parametric_view_quotes_collisions_but_raw_reentry_keeps_the_symbols() {
    let order = json!({"sort":"Ordering","args":["Int"]});
    let raw = json!([[
        "app",
        "compare",
        49167,
        "Bool",
        [["app", "Less", 49167, order, []]]
    ]])
    .to_string();
    let display = display_parametric(&raw).unwrap().unwrap();
    for spelling in ["Ordering", "compare", "Less"] {
        assert!(display.contains(&format!("\"{spelling}\"")), "{display}");
    }
    let script = replay_parametric(&raw).unwrap();
    assert!(script.contains("(declare-sort Ordering 1)"), "{script}");
    assert!(script.contains("(assert (compare Less))"), "{script}");
}
