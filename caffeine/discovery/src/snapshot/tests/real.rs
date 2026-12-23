use super::*;

fn numeral(value: &str) -> Value {
    json!(["app", value, 512, "Real", []])
}

fn quotient(a: Value, b: Value) -> Value {
    json!(["app", "/", 522, "Real", [a, b]])
}

fn relation(right: Value) -> Value {
    logic("=", vec![node("x", "Real", vec![]), right])
}

#[test]
fn parsed_and_folded_thirds_preserve_distinct_snapshot_trees() {
    let parsed = json!([relation(quotient(numeral("-1"), numeral("3")))]);
    let folded = json!([relation(numeral("-1/3"))]);
    let parsed_text = run(parsed.clone());
    let folded_text = run(folded.clone());
    assert!(parsed_text.contains("x = divReal(-1.0, 3.0)"));
    assert_eq!(
        folded_text,
        format!("{}\n{parsed_text}", real::QUOTIENT_NOTE)
    );
    assert!(!reopens_as_division(&parsed_text));
    assert!(reopens_as_division(&folded_text));
    assert!(verify::snapshot(&Snapshot::read(&parsed.to_string()).unwrap(), &folded_text).is_err());
    let folded_snapshot = Snapshot::read(&folded.to_string()).unwrap();
    assert!(verify::snapshot(&folded_snapshot, &parsed_text).is_err());
    let altered_folded = folded_text.replace("divReal(-1.0, 3.0)", "divReal(-2.0, 6.0)");
    assert!(verify::snapshot(&folded_snapshot, &altered_folded).is_err());

    let expected = "(declare-fun x () Real)\n(assert (= x (/ -1.0 3.0)))\n";
    for (raw, text) in [(parsed, parsed_text), (folded, folded_text)] {
        assert_eq!(reopen(&text).unwrap(), expected);
        assert_eq!(replay_parametric(&raw.to_string()).unwrap(), expected);
    }
}

#[test]
fn finite_anum_reentry_uses_signed_exact_decimals() {
    for (captured, printed, smt) in [
        ("2", "2.0", "2.0"),
        ("0", "0.0", "0.0"),
        ("-17", "-17.0", "-17.0"),
        ("-1/40", "-0.025", "-0.025"),
        ("23/16", "1.4375", "1.4375"),
        ("3/10", "0.3", "0.3"),
    ] {
        let raw = json!([relation(numeral(captured))]);
        let text = run(raw.clone());
        assert!(text.contains(&format!("x = {printed}\n")), "{text}");
        assert!(!reopens_as_division(&text));
        let expected = format!("(declare-fun x () Real)\n(assert (= x {smt}))\n");
        assert_eq!(reopen(&text).unwrap(), expected);
        assert_eq!(replay_parametric(&raw.to_string()).unwrap(), expected);
    }
}

#[test]
fn literal_division_can_have_two_finite_fractional_children() {
    let raw = json!([relation(quotient(numeral("1/5"), numeral("3/10")))]);
    let text = run(raw.clone());
    assert!(text.contains("x = divReal(0.2, 0.3)"));
    assert_eq!(
        reopen(&text).unwrap(),
        "(declare-fun x () Real)\n(assert (= x (/ 0.2 0.3)))\n"
    );
}

#[test]
fn preserves_real_ranks_in_nary_arithmetic_and_quantified_patterns() {
    let v = json!(["var", 0, "Real"]);
    let p = pred("P", v.clone());
    let sum = node("+", "Real", vec![v, numeral("1/4"), numeral("2")]);
    let product = node("*", "Real", vec![node("x", "Real", vec![]), numeral("-7")]);
    let fact = json!(["forall", [["v", "Real"]], logic("<", vec![sum, product]),
        {"qid": "bounds", "skid": null, "weight": 1, "patterns": [[p]], "no_patterns": []}]);
    let raw = json!([fact.clone()]);
    let text = run(raw.clone());
    let smt = reopen(&text).unwrap();
    assert!(!text.contains("sort Real"));
    assert!(text.contains("v + 0.25 + 2.0 < x * -7.0"));
    assert!(smt.contains("(< (+ v 0.25 2.0) (* x -7.0)) :qid bounds :pattern ((P v))"));
    assert_eq!(replay_parametric(&raw.to_string()).unwrap(), smt);

    let raw = json!([fact, {"schemes":[["id", [{"var":"A"}], {"var":"A"}]]}]).to_string();
    let text = display_parametric(&raw).unwrap().unwrap();
    assert!(!text.contains("sort Real"));
    assert!(text.contains("v + 0.25 + 2.0"));
    assert!(replay_parametric(&raw).unwrap().contains("(+ v 0.25 2.0)"));
}

#[test]
fn rejects_unsupported_real_forms_and_forged_ranks_in_all_capture_views() {
    let x = node("x", "Real", vec![]);
    let controls = [
        relation(numeral("1/0")),
        relation(numeral("2/6")),
        relation(json!(["app", "2", 513, "Real", []])),
        relation(quotient(node("1", "Int", vec![]), numeral("2"))),
        relation(json!(["app", "/", 522, "Int", [x.clone(), numeral("3")]])),
        relation(json!(["app", "/", 522, "Real", [x.clone()]])),
        relation(json!([
            "app",
            "divReal",
            522,
            "Real",
            [x.clone(), numeral("3")]
        ])),
        relation(json!([
            "app",
            "/",
            518,
            "Real",
            [numeral("1"), numeral("3")]
        ])),
        relation(json!([
            "app",
            "+",
            49167,
            "Real",
            [x.clone(), numeral("2")]
        ])),
        relation(json!(["app", "-", 520, "Real", [x.clone()]])),
        relation(json!(["app", "to_real", 526, "Real", [numeral("1")]])),
        logic("<", vec![x, node("3", "Int", vec![])]),
    ];
    for fact in controls {
        let raw = json!([fact.clone()]).to_string();
        assert!(render(&raw).is_err(), "{raw}");
        assert!(replay_parametric(&raw).is_err(), "{raw}");
        let raw = json!([fact, {"schemes":[["id", [{"var":"A"}], {"var":"A"}]]}]).to_string();
        assert!(display_parametric(&raw).is_err(), "{raw}");
    }
}

#[test]
fn copied_real_sort_cannot_be_redeclared_as_opaque_or_algebraic() {
    let reopened = "sort Real\nspec {\n    show false\n}\n";
    assert!(reopen(reopened).is_err());
    let forged =
        json!([["app", "true", 256, "Bool", []], {"datatypes":[["Real", [["Fake", []]]]]}]);
    assert!(render(&forged.to_string()).is_err());
    assert!(replay_parametric(&forged.to_string()).is_err());
}

#[test]
fn rejects_retired_slash_syntax_and_checks_copied_division_rank() {
    for term in [
        "(x / 3.0)",
        "(1.0 / x)",
        "(1 / 3.0)",
        "(1.0 / -3.0)",
        "(1.0 / 0.0)",
        "1.0 / 3.0",
        "((1.0) / 3.0)",
        "1/3",
        "-1/3",
        "divReal(1, 3.0)",
        "divReal(1.0)",
        "divReal(1.0, 2.0, 3.0)",
    ] {
        let text = format!("constant x: Real\nspec {{\n    x = {term}\n    show false\n}}\n");
        assert!(reopen(&text).is_err(), "{text}");
    }
}

#[test]
fn raw_symbolic_nested_and_zero_divisors_reopen_without_inserting_a_guard() {
    let x = node("x", "Real", vec![]);
    let q = quotient(x.clone(), quotient(numeral("1"), x));
    let fact = relation(quotient(q, numeral("0")));
    let raw = json!([fact.clone()]);
    let text = run(raw.clone());
    assert!(text.contains("x = divReal(divReal(x, divReal(1.0, x)), 0.0)"));
    assert!(!reopens_as_division(&text));
    let expected = "(declare-fun x () Real)\n(assert (= x (/ (/ x (/ 1.0 x)) 0.0)))\n";
    assert_eq!(reopen(&text).unwrap(), expected);
    assert_eq!(replay_parametric(&raw.to_string()).unwrap(), expected);
    let view = display_parametric(&with_scheme(fact)).unwrap().unwrap();
    assert!(view.contains("divReal(divReal((x: Real), divReal(1.0, (x: Real))), 0.0)"));
}

#[test]
fn real_quotient_surface_name_is_reserved_and_captured_user_symbol_is_escaped() {
    let text = "constant divReal: Real\nspec {\n    show false\n}\n";
    assert!(reopen(text).is_err());
    let x = node("divReal", "Real", vec![]);
    let tree = json!([relation(quotient(x, numeral("0")))]);
    let copy = run(tree);
    assert_eq!(aliases(&copy).unwrap().len(), 1);
    assert!(copy.contains("divReal(__z3_symbol_6469765265616c, 0.0)"));
    assert!(
        reopen(&copy)
            .unwrap()
            .contains("(assert (= x (/ divReal 0.0)))")
    );
}

#[test]
fn conditionals_normalize_only_the_interpreted_role_in_every_reader() {
    let g = node("g", "Bool", vec![]);
    let user_if = node("if", "Real", vec![]);
    let division = quotient(numeral("-1"), numeral("3"));
    let conditional = |symbol, kind| json!(["app", symbol, kind, "Real", [g, division, user_if]]);
    let renamed = relation(conditional("if", 260));
    let canonical = relation(conditional("ite", 260));
    let text = run(json!([renamed.clone()]));
    assert_eq!(text, run(json!([canonical])));
    assert!(text.contains("constant __z3_symbol_6966: Real"));
    assert!(text.contains("if g then divReal(-1.0, 3.0) else __z3_symbol_6966"));
    let reopened = reopen(&text).unwrap();
    let assertion = "(assert (= x (ite g (/ -1.0 3.0) if)))";
    assert!(reopened.contains(assertion));
    assert!(reopened.contains("(declare-fun if () Real)"));

    let typed = with_scheme(renamed);
    let view = display_parametric(&typed).unwrap().unwrap();
    assert!(
        view.contains("if (g: Bool) then divReal(-1.0, 3.0) else (\"if\": Real)"),
        "{view}"
    );
    let script = replay_parametric(&typed).unwrap();
    assert!(script.contains(assertion));
    assert!(script.contains("(declare-fun if () Real)"));
    for bad in [conditional("if", 265), conditional("other", 260)] {
        let fact = relation(bad);
        assert!(render(&json!([fact.clone()]).to_string()).is_err());
        let typed = with_scheme(fact);
        assert!(display_parametric(&typed).is_err());
        assert!(replay_parametric(&typed).is_err());
    }
}

fn with_scheme(fact: Value) -> String {
    json!([fact, {"schemes":[["id", [{"var":"A"}], {"var":"A"}]]}]).to_string()
}

#[test]
fn real_literals_coexist_with_native_euclidean_calls_and_user_aliases() {
    let integer = |n| node(n, "Int", vec![]);
    let rem = node("mod", "Int", vec![integer("-17"), integer("5")]);
    let native = node("div", "Int", vec![rem, integer("3")]);
    let user_div = node("$caffeine.user.div", "Real", vec![numeral("2/3")]);
    let user_mod = node("$caffeine.user.mod", "Int", vec![integer("0")]);
    let fact = logic(
        "and",
        vec![relation(user_div), logic("=", vec![native, user_mod])],
    );
    let raw = json!([fact.clone()]);
    let text = run(raw.clone());
    assert!(text.contains("div(divReal(2.0, 3.0))"));
    assert!(text.contains("divEuclid(remEuclid(-17, 5), 3) = mod(0)"));
    assert!(reopens_as_division(&text));
    let smt = reopen(&text).unwrap();
    let assertion = "(assert (and (= x (|$caffeine.user.div| (/ 2.0 3.0))) (= (div (mod -17 5) 3) (|$caffeine.user.mod| 0))))";
    assert!(smt.contains(assertion));
    assert!(
        replay_parametric(&raw.to_string())
            .unwrap()
            .contains(assertion)
    );
    let typed = with_scheme(fact);
    let text = display_parametric(&typed).unwrap().unwrap();
    assert!(text.starts_with(real::QUOTIENT_NOTE));
    assert!(text.contains("divEuclid(remEuclid(-17, 5), 3)"));
    assert!(replay_parametric(&typed).unwrap().contains(assertion));
}

#[test]
fn too_wide_finite_decimals_copy_as_disclosed_exact_quotients() {
    for exponent in [1233usize, 1234, 4095] {
        let denominator = num_bigint::BigUint::from(1u8) << exponent;
        let raw = json!([relation(numeral(&format!("1/{denominator}")))]);
        let text = run(raw.clone());
        assert_eq!(reopens_as_division(&text), exponent > 1233);
        let smt = reopen(&text).unwrap();
        assert_eq!(smt, replay_parametric(&raw.to_string()).unwrap());
        if exponent > 1233 {
            assert!(text.contains(&format!("divReal(1.0, {denominator}.0)")));
            assert!(smt.contains(&format!("(/ 1.0 {denominator}.0)")));
        }
    }
}
