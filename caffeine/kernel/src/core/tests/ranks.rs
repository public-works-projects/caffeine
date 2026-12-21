use super::*;

#[test]
fn integer_multiplication_prints_as_an_opaque_int_operator() {
    let mut env = Env::default();
    add(&mut env, "Int", DeclKind::Sort);
    let inputs = vec!["Int".into(), "Int".into()];
    let invalid = declaration(
        "$int.mul",
        DeclKind::Function(inputs.clone(), "Bool".into()),
    );
    assert!(
        env.declare(&invalid)
            .unwrap_err()
            .message
            .contains("invalid rank")
    );
    add(
        &mut env,
        "$int.mul",
        DeclKind::Function(inputs, "Int".into()),
    );
    for literal in ["$int.1", "$int.2"] {
        add(&mut env, literal, DeclKind::Function(vec![], "Int".into()));
    }
    let product = app("$int.mul", vec![name("$int.1"), name("$int.2")]);
    let pretty = env.lower(&product, &Locals::new(), POS).unwrap();
    assert_eq!(pretty.to_string(), "(1 * 2)");
    let goal = eq(product, name("$int.2"));
    let goal = env.lower(&goal, &Locals::new(), POS).unwrap();
    assert!(ground::refute(&env, &[], &goal).is_err());
}
