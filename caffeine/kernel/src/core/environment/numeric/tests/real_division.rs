use super::*;

#[test]
fn real_division_rank_and_nested_source_readback_are_exact() {
    let env = environment(&[
        declaration("Int", DeclKind::Sort),
        declaration("Real", DeclKind::Sort),
        rank("$real.div", &["Real", "Real"], "Real"),
        rank("$real.-2/3", &[], "Real"),
        rank("$int.0", &[], "Int"),
    ]);
    let locals = Locals::from([("x".into(), "Real".into())]);
    let inner = apply("$real.div", &["$real.-2/3", "x"]);
    let expr = Expr::App("$real.div".into(), vec![Expr::Name("x".into()), inner]);
    let term = env.lower(&expr, &locals, POS).unwrap();
    assert_eq!(term.sort(), "Real");
    assert_eq!(term.to_expr(&Default::default()), expr);
    assert_eq!(
        term.to_string(),
        "divReal(x, divReal(divReal(-2.0, 3.0), x))"
    );
    for expr in [
        apply("$real.div", &["x", "$int.0"]),
        apply("$real.div", &["x"]),
        apply("divReal", &["x", "x"]),
    ] {
        assert!(env.lower(&expr, &locals, POS).is_err(), "{expr:?}");
    }
}

#[test]
fn div_real_is_reserved_but_the_internal_rank_is_not_polymorphic() {
    let mut env = environment(&[declaration("Real", DeclKind::Sort)]);
    let mut generic = rank("$real.div", &["Real", "Real"], "Real");
    generic.sort_params.push("A".into());
    for forged in [
        declaration("divReal", DeclKind::Sort),
        rank("divReal", &["Real", "Real"], "Real"),
        rank("$real.div", &["Real", "Real"], BOOL),
        generic,
    ] {
        assert!(env.declare(&forged, |_| false).is_err(), "{forged:?}");
    }
    let binder = Param {
        name: "divReal".into(),
        sort: "Real".into(),
    };
    assert!(
        env.lower(
            &Expr::Forall(binder, Box::new(Expr::False)),
            &Locals::new(),
            POS
        )
        .is_err()
    );
}
