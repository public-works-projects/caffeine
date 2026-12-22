use super::*;
use crate::core::Kind;

#[test]
fn finite_constructor_products_cover_bool_and_existing_datatypes() {
    let mut env = Env::default();
    declare(&mut env, "One", DeclKind::Data(vec![constructor("k", &[])]));
    declare(
        &mut env,
        "Wrapped",
        DeclKind::Data(vec![constructor("wrap", &["One"])]),
    );
    declare(
        &mut env,
        "Choice",
        DeclKind::Data(vec![constructor("choose", &[BOOL, "Wrapped"])]),
    );
    signature(&mut env, "x", &[], "Wrapped");
    signature(&mut env, "y", &[], "Wrapped");
    signature(&mut env, "c", &[], "Choice");
    let all_equal = Term::eq(constant(&env, "x"), constant(&env, "y"));
    assert_eq!(refute(&env, &[], &all_equal), Ok(()));

    let wrap_k = app("wrap", vec![name("k")]);
    let make = |flag| {
        Expr::Eq(
            Box::new(name("c")),
            Box::new(app("choose", vec![flag, wrap_k.clone()])),
        )
    };
    let true_expr = Expr::Imp(Box::new(Expr::False), Box::new(Expr::False));
    let first = make(true_expr);
    let second = make(Expr::False);
    let covers = lower(&env, &Expr::Or(Box::new(first.clone()), Box::new(second)));
    assert_eq!(refute(&env, &[], &covers), Ok(()));
    assert!(refute(&env, &[], &lower(&env, &first)).is_err());
}

#[test]
fn bool_equality_within_function_arguments_can_be_false_or_true() {
    let mut env = functions();
    signature(&mut env, "g", &[BOOL], "A");
    let antecedent = Term::eq(constant(&env, "a"), constant(&env, "b"));
    let ab = Expr::Eq(Box::new(name("a")), Box::new(name("b")));
    let aa = Expr::Eq(Box::new(name("a")), Box::new(name("a")));
    let goal = Term::eq(
        lower(&env, &app("g", vec![ab])),
        lower(&env, &app("g", vec![aa])),
    );
    assert_eq!(refute(&env, &[antecedent], &goal), Ok(()));
    assert!(refute(&env, &[], &goal).is_err());
}

#[test]
fn nonboolean_conditional_is_equal_to_its_selected_branch() {
    let env = functions();
    let a = constant(&env, "a");
    let b = constant(&env, "b");
    let p = lower(&env, &app("P", vec![name("a")]));
    let ite = Term::new(
        "A",
        Kind::App("$ite.A".into(), vec![p.clone(), a.clone(), b.clone()]),
    );
    let equals_a = Term::eq(ite.clone(), a);
    let equals_b = Term::eq(ite, b);
    assert_eq!(refute(&env, std::slice::from_ref(&p), &equals_a), Ok(()));
    assert_eq!(
        refute(&env, &[Term::imp(p, falsity(&env))], &equals_b),
        Ok(())
    );
    assert!(refute(&env, &[], &equals_a).is_err());
    assert!(refute(&env, &[], &equals_b).is_err());
}

#[test]
fn binary_agreement_needs_the_two_guarded_disagreements_and_both_instances() {
    let mut env = functions();
    for c in ["s", "t", "u", "v", "xa", "xb"] {
        signature(&mut env, c, &[], "A");
    }
    signature(&mut env, "read", &["A", "A"], "A");
    signature(&mut env, "eval", &["A", "A"], "A");
    signature(&mut env, "free", &["A", "A"], BOOL);
    signature(&mut env, "apply", &["A", "A"], "A");
    let call = |head, a, b| app(head, vec![name(a), name(b)]);
    let equal = |a: Expr, b: Expr| Expr::Eq(Box::new(a), Box::new(b));
    let implies = |a: Expr, b: Expr| Expr::Imp(Box::new(a), Box::new(b));
    let or = |a: Expr, b: Expr| Expr::Or(Box::new(a), Box::new(b));
    let child_equal = |child| equal(call("eval", child, "s"), call("eval", child, "t"));
    let parent = |state| {
        app(
            "apply",
            vec![call("eval", "u", state), call("eval", "v", state)],
        )
    };
    let mut facts = Vec::new();
    for (child, witness) in [("u", "xa"), ("v", "xb")] {
        let child_eq = child_equal(child);
        let read_eq = equal(call("read", "s", witness), call("read", "t", witness));
        let left = call("free", witness, "u");
        let right = call("free", witness, "v");
        facts.push(lower(
            &env,
            &or(child_eq.clone(), call("free", witness, child)),
        ));
        facts.push(lower(
            &env,
            &or(child_eq, implies(read_eq.clone(), Expr::False)),
        ));
        facts.push(lower(&env, &implies(or(left, right), read_eq)));
    }
    let goal = lower(&env, &equal(parent("s"), parent("t")));
    assert_eq!(refute(&env, &facts, &goal), Ok(()));
    for omitted in [2, 5] {
        let mut incomplete = facts.clone();
        incomplete.remove(omitted);
        let error = refute(&env, &incomplete, &goal).unwrap_err().message();
        assert!(error.contains("The ground facts still allow the goal to be false."));
        assert!(
            error.contains(
                "(apply(eval(u, s), eval(v, s)) = apply(eval(u, t), eval(v, t))) is false"
            )
        );
    }
}
