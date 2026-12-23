use super::*;

fn n(number: &str) -> Value {
    node(number, "Int", vec![])
}

fn eq(lhs: Value, rhs: Value) -> Value {
    logic("=", vec![lhs, rhs])
}

#[test]
fn signed_division_and_modulus_round_trip_without_reassociation() {
    let div = node("div", "Int", vec![n("-17"), n("-5")]);
    let product = node("*", "Int", vec![div, n("4")]);
    let nested = node(
        "mod",
        "Int",
        vec![n("5"), node("div", "Int", vec![n("8"), n("3")])],
    );
    let sum = node("+", "Int", vec![product, n("2")]);
    let raw = json!([eq(sum, nested)]).to_string();
    let source = render(&raw).unwrap();
    assert!(source.contains("divEuclid(-17, -5) * 4 + 2 = remEuclid(5, divEuclid(8, 3))"));
    verify(&raw).unwrap();
    let script = "(assert (= (+ (* (div -17 -5) 4) 2) (mod 5 (div 8 3))))\n";
    assert_eq!(reopen(&source).unwrap(), script);
    assert_eq!(replay_parametric(&raw).unwrap(), script);

    let manual = "spec {\n    remEuclid(divEuclid(-17, -5), 4) * 2 + 1 = 5\n    show false\n}\n";
    assert_eq!(
        reopen(manual).unwrap(),
        "(assert (= (+ (* (mod (div -17 -5) 4) 2) 1) 5))\n"
    );
}

#[test]
fn native_division_and_user_names_are_distinct_in_an_ordered_copy() {
    let opaque = node("$caffeine.user.div", "Int", vec![n("2"), n("3")]);
    let divided = node("div", "Int", vec![n("2"), n("3")]);
    let raw = json!([
        eq(opaque, divided),
        ["forall", [["$caffeine.user.mod", "Int"]],
         eq(node("mod", "Int", vec![json!(["var", 0, "Int"]), n("3")]), n("0")),
         {"qid":"mod", "skid":"$caffeine.user.div", "weight":1,
          "patterns":[], "no_patterns":[]}],
        pred("p", node("x", "mod", vec![])),
    ]);
    let source = run(raw);
    assert!(source.contains("function div(Int, Int) -> Int"));
    assert!(source.contains("div(2, 3) = divEuclid(2, 3)"));
    assert!(source.contains("forall mod: Int @qid(mod) @skid(\"$caffeine.user.div\")"));
    assert!(source.contains("remEuclid(mod, 3) = 0"));
    let script = reopen(&source).unwrap();
    assert!(script.contains("(declare-sort mod 0)"));
    assert!(script.contains("(declare-fun |$caffeine.user.div| (Int Int) Int)"));
    assert!(script.contains("(= (|$caffeine.user.div| 2 3) (div 2 3))"));
    assert!(script.contains("(forall ((|$caffeine.user.mod| Int))"));
    assert!(
        script
            .contains("(= (mod |$caffeine.user.mod| 3) 0) :qid mod :skolemid |$caffeine.user.div|")
    );
}

#[test]
fn datatype_constructor_and_selector_aliases_round_trip() {
    let sort = json!({"datatype":"Box"});
    let packed = json!(["app", "$caffeine.user.div", 2048, sort, [n("7")]]);
    let selected = json!(["app", "$caffeine.user.mod", 2051, "Int", [packed]]);
    let raw = json!([
        eq(selected, n("7")),
        {"datatypes":[["Box", [["$caffeine.user.div", [["$caffeine.user.mod", "Int"]]]]]]}
    ]);
    let source = run(raw);
    assert!(source.contains("data Box = div(mod: Int)"));
    assert!(source.contains("mod(div(7)) = 7"));
    assert_eq!(
        reopen(&source).unwrap(),
        "(declare-datatypes ((Box 0)) (((|$caffeine.user.div| (|$caffeine.user.mod| Int)))))\n\
         (assert (= (|$caffeine.user.mod| (|$caffeine.user.div| 7)) 7))\n"
    );
}

#[test]
fn legacy_opaque_names_keep_their_declaration_or_fail_on_a_native_collision() {
    let opaque = json!(["app", "div", 49167, "A", [constant("a")]]);
    let surface = run(json!([eq(opaque, constant("b"))]));
    assert!(surface.contains("function __z3_symbol_646976(A) -> A"));
    assert_eq!(
        aliases(&surface).unwrap(),
        ["__z3_symbol_646976 represents \"div\""]
    );
    assert!(
        reopen(&surface)
            .unwrap()
            .contains("(declare-fun div (A) A)")
    );

    let unfair = json!(["app", "div", 49167, "Int", [n("2"), n("3")]]);
    let raw = json!([eq(unfair, n("0"))]).to_string();
    let surface = render(&raw).unwrap();
    assert!(reopen(&surface).is_err());
    assert!(reopen("spec {\n    div(1, 2) = 0\n    show false\n}\n").is_err());
}

#[test]
fn parametric_display_and_replay_keep_the_euclidean_kind_and_term_aliases() {
    let raw = json!([
        ["forall", [["$caffeine.user.mod", "Int"]],
         eq(node("div", "Int", vec![json!(["var", 0, "Int"]), n("-5")]),
            node("$caffeine.user.div", "Int", vec![n("1")])),
         {"qid":"div", "skid":null, "weight":1, "patterns":[], "no_patterns":[]}],
        {"schemes": [["identity", [{"var":"S"}], {"var":"S"}]]},
    ])
    .to_string();
    let view = display_parametric(&raw).unwrap().unwrap();
    assert!(view.contains("function div(Int) -> Int"));
    assert!(
        view.contains("forall mod: Int @qid(div). (divEuclid(mod, -5) = div[(Int) -> Int](1))")
    );
    let script = replay_parametric(&raw).unwrap();
    assert!(script.contains("(declare-fun |$caffeine.user.div| (Int) Int)"));
    assert!(script.contains("(forall ((|$caffeine.user.mod| Int)) (! (= (div |$caffeine.user.mod| -5) (|$caffeine.user.div| 1)) :qid div))"));
}

#[test]
fn snapshot_calls_require_native_euclidean_names_and_ranks() {
    for term in [
        "1 div 2",
        "1 mod 2",
        "divEuclid",
        "divEuclid(1)",
        "remEuclid(1, 2, 3)",
        "divEuclid(true, 2)",
        "divTrunc(1, 2)",
        "remTrunc(1, 2)",
        "divFloor(1, 2)",
        "modFloor(1, 2)",
    ] {
        let source = format!("spec {{\n    {term} = 0\n    show false\n}}\n");
        assert!(reopen(&source).is_err(), "{source}");
    }
}

#[test]
fn all_division_names_are_reserved_and_raw_collisions_remain_reversible() {
    for name in [
        "divEuclid",
        "remEuclid",
        "divTrunc",
        "remTrunc",
        "divFloor",
        "modFloor",
    ] {
        let source = format!("constant {name}: Int\nspec {{\n    true\n    show false\n}}\n");
        assert!(reopen(&source).is_err(), "{source}");
        let source = format!("spec {{\n    forall {name}: Int. true\n    show false\n}}\n");
        assert!(reopen(&source).is_err(), "{source}");

        let raw = json!([eq(node(name, "Int", vec![]), n("0"))]);
        let escaped = run(raw);
        assert_eq!(aliases(&escaped).unwrap().len(), 1, "{escaped}");
        assert!(
            reopen(&escaped)
                .unwrap()
                .contains(&format!("(assert (= {name} 0))")),
            "{escaped}"
        );
    }
}

#[test]
fn captured_division_rejects_wrong_kinds_and_ranks_everywhere() {
    let pair = || vec![n("2"), n("3")];
    for (head, kind, sort, args) in [
        ("rem", 524, "Int", pair()),
        ("/", 522, "Real", pair()),
        ("div", 522, "Int", pair()),
        ("mod", 524, "Int", pair()),
        ("mod", 523, "Int", pair()),
        ("+", 525, "Int", pair()),
        ("div", 523, "Int", vec![n("1")]),
        ("mod", 525, "Int", vec![n("1"), n("2"), n("3")]),
        (
            "div",
            523,
            "Int",
            vec![node("false", "Bool", vec![]), n("1")],
        ),
        ("mod", 525, "Bool", pair()),
    ] {
        let fact = eq(json!(["app", head, kind, sort, args]), n("0"));
        let raw = json!([fact.clone()]).to_string();
        assert!(render(&raw).is_err(), "{raw}");
        assert!(replay_parametric(&raw).is_err(), "{raw}");
        let raw = json!([fact, {"schemes":[["id", [{"var":"A"}], {"var":"A"}]]}]).to_string();
        assert!(display_parametric(&raw).is_err(), "{raw}");
    }
}
