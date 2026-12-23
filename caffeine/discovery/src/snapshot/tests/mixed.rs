use super::*;

fn app(head: &str, kind: u64, sort: &str, args: Vec<Value>) -> Value {
    json!(["app", head, kind, sort, args])
}

fn with_scheme(fact: Value) -> String {
    json!([fact, {"schemes":[["id", [{"var":"A"}], {"var":"A"}]]}]).to_string()
}

#[test]
fn copies_nested_mixed_applications_at_their_native_ranks() {
    let x = node("x", "Real", vec![]);
    let floor = app("to_int", 527, "Int", vec![x.clone()]);
    let embedded = app("to_real", 526, "Real", vec![floor.clone()]);
    let fact = logic(
        "and",
        vec![
            app("is_int", 528, "Bool", vec![embedded.clone()]),
            logic("=", vec![embedded, x]),
            logic("=", vec![floor, node("n", "Int", vec![])]),
        ],
    );
    let raw = json!([fact.clone()]);
    let text = run(raw.clone());
    assert!(text.contains(
        "isInt(toReal(floorToInt(x))) and toReal(floorToInt(x)) = x and floorToInt(x) = n"
    ));
    let assertion =
        "(assert (and (is_int (to_real (to_int x))) (= (to_real (to_int x)) x) (= (to_int x) n)))";
    assert!(reopen(&text).unwrap().contains(assertion));
    assert!(
        replay_parametric(&raw.to_string())
            .unwrap()
            .contains(assertion)
    );
    let typed = with_scheme(fact);
    let view = display_parametric(&typed).unwrap().unwrap();
    assert!(
        view.contains("isInt(toReal(floorToInt((x: Real))))"),
        "{view}"
    );
    assert!(replay_parametric(&typed).unwrap().contains(assertion));
}

#[test]
fn mixed_builtins_do_not_take_over_user_aliases() {
    for (surface, native, kind, input, output) in [
        ("toReal", "to_real", 526, "Int", "Real"),
        ("floorToInt", "to_int", 527, "Real", "Int"),
        ("isInt", "is_int", 528, "Real", "Bool"),
    ] {
        let x = node("x", input, vec![]);
        let alias = format!("$caffeine.user.{native}");
        let arbitrary = node(&alias, output, vec![x.clone()]);
        let interpreted = app(native, kind, output, vec![x]);
        let fact = logic("=", vec![arbitrary, interpreted]);
        let text = run(json!([fact.clone()]));
        assert!(
            text.contains(&format!("{native}(x) = {surface}(x)")),
            "{text}"
        );
        let declaration = format!("(declare-fun |{alias}| ({input}) {output})");
        let assertion = format!("(assert (= (|{alias}| x) ({native} x)))");
        let smt = reopen(&text).unwrap();
        assert!(smt.contains(&declaration) && smt.contains(&assertion));
        let typed = with_scheme(fact);
        let view = display_parametric(&typed).unwrap().unwrap();
        assert!(
            view.contains(&format!("{native}[({input}) -> {output}]")),
            "{view}"
        );
        assert!(view.contains(&format!("{surface}((x: {input}))")), "{view}");
        let smt = replay_parametric(&typed).unwrap();
        assert!(smt.contains(&declaration) && smt.contains(&assertion));
    }
}

#[test]
fn opaque_solver_names_that_match_source_calls_are_escaped() {
    for name in ["toReal", "floorToInt", "isInt"] {
        let authored = format!("constant {name}: Real\nspec {{\n    show false\n}}\n");
        assert!(reopen(&authored).is_err());
        let opaque = node(name, "Real", vec![]);
        let text = run(json!([logic("=", vec![opaque, node("x", "Real", vec![])])]));
        assert_eq!(aliases(&text).unwrap().len(), 1);
        let smt = reopen(&text).unwrap();
        assert!(smt.contains(&format!("(declare-fun {name} () Real)")));
        assert!(smt.contains(&format!("(assert (= {name} x))")));
    }
}

#[test]
fn opaque_solver_names_with_former_source_spellings_need_no_alias() {
    for name in ["real", "floor", "is_integer"] {
        let opaque = node(name, "Real", vec![]);
        let text = run(json!([logic("=", vec![opaque, node("x", "Real", vec![])])]));
        assert!(text.contains(&format!("constant {name}: Real")), "{text}");
        assert!(aliases(&text).unwrap().is_empty());
        let smt = reopen(&text).unwrap();
        assert!(smt.contains(&format!("(declare-fun {name} () Real)")));
        assert!(smt.contains(&format!("(assert (= {name} x))")));
    }
}

#[test]
fn rejects_wrong_kinds_arities_and_same_sort_cast_overloads() {
    let n = node("n", "Int", vec![]);
    let x = node("x", "Real", vec![]);
    for bad in [
        app("to_real", 526, "Real", vec![x.clone()]),
        app("to_int", 527, "Int", vec![n.clone()]),
        app("is_int", 528, "Bool", vec![n.clone()]),
        app("to_real", 526, "Int", vec![n.clone()]),
        app("is_int", 528, "Int", vec![x.clone()]),
        app("to_int", 527, "Int", vec![]),
        app("is_int", 528, "Bool", vec![x.clone(), x.clone()]),
        app("to_real", 527, "Real", vec![n.clone()]),
        app("anything", 526, "Real", vec![n.clone()]),
        app("to_real", 49167, "Real", vec![n]),
        app("to_int", 49167, "Int", vec![x.clone()]),
        app("is_int", 49167, "Bool", vec![x]),
    ] {
        let fact = logic("=", vec![bad.clone(), bad]);
        let raw = json!([fact.clone()]).to_string();
        assert!(render(&raw).is_err(), "{raw}");
        let typed = with_scheme(fact);
        assert!(display_parametric(&typed).is_err(), "{typed}");
        assert!(replay_parametric(&typed).is_err(), "{typed}");
    }
}

#[test]
fn reentry_rejects_wrong_source_ranks_and_native_shadowing() {
    for invalid in [
        "toReal(1.0) = 1.0",
        "floorToInt(1) = 1",
        "isInt(1)",
        "isInt()",
        "floorToInt(1.0, 2.0) = 1",
    ] {
        let input = format!("spec {{\n    {invalid}\n    show false\n}}\n");
        assert!(reopen(&input).is_err(), "{input}");
    }
    let binder = super::super::term_symbol("to_real");
    let input =
        format!("spec {{\n    forall {binder}: Real. {binder} = toReal(1)\n    show false\n}}\n");
    assert!(
        reopen(&input)
            .unwrap_err()
            .contains("'to_real' is hidden by a binder")
    );
    let raw = json!([["forall", [["to_real", "Real"]], logic("=", vec![json!(["var", 0, "Real"]),
        app("to_real", 526, "Real", vec![node("1", "Int", vec![])])]),
        {"qid": null, "skid": null, "weight": 1, "patterns": [], "no_patterns": []}]])
    .to_string();
    assert!(
        replay_parametric(&raw)
            .unwrap_err()
            .contains("'to_real' is hidden by a binder")
    );
}
