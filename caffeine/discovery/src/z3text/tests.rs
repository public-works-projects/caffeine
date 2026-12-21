use super::*;

#[test]
fn shows_quantification_and_distinct_trigger_groups() {
    let observed = "(forall ((x cf_A)) (! (or (not (cf_P x)) (cf_P (cf_f x))) :pattern ((cf_f x) (cf_P x)) :pattern ((cf_g x)) :qid cf_step :weight 0))";
    assert_eq!(
        render(observed).unwrap(),
        "(forall x: A. (((not P(x)) or P(f(x))) trigger {f(x), P(x)} trigger {g(x)} @qid(step) @weight(0)))"
    );
}

#[test]
fn preserves_simultaneous_lets_and_solver_symbols() {
    let observed = "(let (($x1 (cf_P cf_x!0)) ($x2 cf_x)) (=> $x1 (cf_Q $x2)))";
    assert_eq!(
        render(observed).unwrap(),
        "(let $x1 = P(cf_x!0), $x2 = x in ($x1 implies Q($x2)))"
    );
    assert_eq!(
        render("(forall ((x cf_A)) (= cf_x x))").unwrap(),
        "(forall |x|: A. (x = |x|))"
    );
}

#[test]
fn preserves_quoted_tokens_and_supports_comments() {
    assert_eq!(
        render("(cf_f |a space (or ;) here|  ; comment\n \"their \"\"value\"\"\")").unwrap(),
        "f(|a space (or ;) here|, \"their \"\"value\"\"\")"
    );
}

#[test]
fn renders_qualified_operators_without_dropping_parameters() {
    assert_eq!(
        render("((_ extract 3 0) cf_bits)").unwrap(),
        "(_ extract 3 0)(bits)"
    );
    assert_eq!(
        render("(= (as const (Array Int Bool)) (_ bv1 8))").unwrap(),
        "((as const (Array Int Bool)) = (_ bv1 8))"
    );
}

#[test]
fn decodes_only_canonical_source_names() {
    assert_eq!(
        render("(cf_$3A9$_value cf_var$3BB$)"),
        Ok("Ω_value(varλ)".to_string())
    );
    for invalid in [
        "cf_",
        "cf_0x",
        "cf_foo!0",
        "cf_$03A9$",
        "cf_$3a9$",
        "cf_$41$",
    ] {
        assert!(source_name(invalid).is_none(), "{invalid}");
    }
}

#[test]
fn evidence_bindings_use_source_symbols_and_keep_order() {
    let (display, hint) = event("requested (cf_step cf_a (cf_f cf_b))");
    assert_eq!(display, "requested step(a, f(b))");
    let (name, args) = hint.unwrap();
    assert_eq!(name, "step");
    assert!(matches!(
        &args[..],
        [Expr::Name(a), Expr::App(f, inner)]
            if a == "a" && f == "f" && matches!(&inner[..], [Expr::Name(b)] if b == "b")
    ));
}

#[test]
fn unknown_and_malformed_events_supply_no_hints() {
    assert_eq!(
        event("requested (cf_step (cf_f cf_a!0))").0,
        "requested step(f(cf_a!0))"
    );
    assert!(event("requested (cf_step (cf_f cf_a!0))").1.is_none());
    for raw in [
        "batch (complete 2 2 0 0)",
        "requested incomplete",
        "requested (cf_step",
    ] {
        let (display, hint) = event(raw);
        assert_eq!(display, raw);
        assert!(hint.is_none());
    }
}
