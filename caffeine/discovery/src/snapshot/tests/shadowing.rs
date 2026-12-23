use super::*;

#[test]
fn a_binder_cannot_shadow_an_operator_emitted_by_surface_reentry() {
    for (binder, term, operator) in [
        ("__z3_symbol_2f", "divReal(1.0, 3.0)", "/"),
        ("__z3_symbol_2f", "divReal(1.0, __z3_symbol_2f)", "/"),
        ("__z3_symbol_2b", "1.0 + 2.0", "+"),
        ("__z3_symbol_697465", "if true then 1.0 else 2.0", "ite"),
    ] {
        let input =
            format!("spec {{\n    forall {binder}: Real. {binder} = {term}\n    show false\n}}\n");
        let error = reopen(&input).unwrap_err();
        assert!(
            error.contains(&format!("'{operator}' is hidden by a binder")),
            "{error}"
        );
    }
}

fn quantified(binder: &str, right: Value) -> String {
    let equality = logic("=", vec![json!(["var", 0, "Real"]), right]);
    json!([["forall", [[binder, "Real"]], equality,
        {"qid": null, "skid": null, "weight": 1, "patterns": [], "no_patterns": []}
    ]])
    .to_string()
}

fn real(number: &str) -> Value {
    json!(["app", number, 512, "Real", []])
}

#[test]
fn typed_reentry_checks_synthesized_and_normalized_operator_names() {
    for (binder, right) in [
        ("/", real("1/3")),
        (
            "/",
            json!(["app", "/", 522, "Real", [real("1"), real("3")]]),
        ),
        (
            "ite",
            json!([
                "app",
                "if",
                260,
                "Real",
                [node("true", "Bool", vec![]), real("1"), real("2")]
            ]),
        ),
        (
            "+",
            json!(["app", "+", 518, "Real", [real("1"), real("2")]]),
        ),
    ] {
        let raw = quantified(binder, right);
        let error = replay_parametric(&raw).unwrap_err();
        assert!(
            error.contains(&format!("'{binder}' is hidden by a binder")),
            "{error}"
        );
    }
}

#[test]
fn a_slash_binder_remains_usable_when_the_numeral_reopens_as_a_decimal() {
    let raw = quantified("/", real("1/4"));
    let text = render(&raw).unwrap();
    let expected = "(assert (forall ((|/| Real)) (= |/| 0.25)))\n";
    assert_eq!(reopen(&text).unwrap(), expected);
    assert_eq!(replay_parametric(&raw).unwrap(), expected);
    assert!(!reopens_as_division(&text));
}
