use super::*;
use crate::core::ground::{Failure, MAX_TERMS};

fn family(env: &mut Env, name: &str, constructors: Vec<Constructor>) {
    env.declare(
        &Decl {
            sort_params: vec!["A".into()],
            name: name.into(),
            kind: DeclKind::Data(constructors),
            pos: POS,
        },
        |_| false,
    )
    .unwrap();
}

#[test]
fn option_of_bool_still_has_exact_finite_coverage() {
    let mut env = Env::default();
    family(
        &mut env,
        "Option",
        vec![constructor("None", &[]), constructor("Some", &["A"])],
    );
    signature(&mut env, "x", &[], "Option[Bool]");
    let x = constant(&env, "x");
    let none = Term::eq(x.clone(), constant(&env, "None[Bool]"));
    let some = |value| Term::eq(x.clone(), lower(&env, &app("Some[Bool]", vec![value])));
    let some_false = some(Expr::False);
    let some_true = some(Expr::Imp(Box::new(Expr::False), Box::new(Expr::False)));
    let covered = Term::disj(none.clone(), Term::disj(some_false.clone(), some_true));
    assert_eq!(refute(&env, &[], &covered), Ok(()));

    let error = refute(&env, &[], &Term::disj(none, some_false)).unwrap_err();
    assert!(matches!(error, Failure::Assignment(row) if !row.partial_datatypes));
}

#[test]
fn coverage_expands_applied_field_sorts_without_observed_constructor_terms() {
    let mut env = Env::default();
    declare(
        &mut env,
        "Unit",
        DeclKind::Data(vec![constructor("unit", &[])]),
    );
    family(&mut env, "Box", vec![constructor("Pack", &["A"])]);
    signature(&mut env, "x", &[], "Box[Box[Unit]]");
    signature(&mut env, "y", &[], "Box[Box[Unit]]");
    let goal = Term::eq(constant(&env, "x"), constant(&env, "y"));
    assert_eq!(refute(&env, &[], &goal), Ok(()));
}

fn rose_trees() -> Env {
    let mut env = Env::default();
    family(
        &mut env,
        "List",
        vec![
            constructor("Nil", &[]),
            constructor("Cons", &["A", "List[A]"]),
        ],
    );
    declare(
        &mut env,
        "Tree",
        DeclKind::Data(vec![constructor("Node", &["List[Tree]"])]),
    );
    for name in ["t", "u"] {
        signature(&mut env, name, &[], "Tree");
    }
    env
}

#[test]
fn applied_list_constructors_decompose_and_clash() {
    let env = rose_trees();
    let nil = || name("Nil[Tree]");
    let cons = |head| lower(&env, &app("Cons[Tree]", vec![name(head), nil()]));
    let t = cons("t");
    let u = cons("u");
    let same_head = Term::eq(constant(&env, "t"), constant(&env, "u"));
    assert_eq!(refute(&env, &[Term::eq(t.clone(), u)], &same_head), Ok(()));
    let clash = Term::eq(t, lower(&env, &nil()));
    assert_eq!(refute(&env, &[clash], &falsity(&env)), Ok(()));
}

#[test]
fn a_node_list_cycle_is_impossible_but_opaque_calls_do_not_supply_edges() {
    let mut env = rose_trees();
    signature(&mut env, "f", &["Tree"], "Tree");
    let node_list = |head| {
        let spine = app("Cons[Tree]", vec![head, name("Nil[Tree]")]);
        let node = lower(&env, &app("Node", vec![spine]));
        Term::eq(constant(&env, "t"), node)
    };
    let cyclic = node_list(name("t"));
    assert_eq!(refute(&env, &[cyclic], &falsity(&env)), Ok(()));
    let acyclic = node_list(app("f", vec![name("t")]));
    let error = refute(&env, &[acyclic], &falsity(&env)).unwrap_err();
    assert!(matches!(error, Failure::Assignment(row) if row.partial_datatypes));
}

#[test]
fn ground_budget_exhaustion_during_specialization_is_explicit() {
    let env = rose_trees();
    let mut carriers = super::super::Carriers::new(&env);
    assert_eq!(
        carriers.prepare(std::iter::once("Tree"), &mut Budget(32)),
        Err(LIMIT)
    );
}

#[test]
fn too_many_reachable_specializations_fail_the_check() {
    let mut env = Env::default();
    family(&mut env, "Box", vec![constructor("Pack", &["A"])]);
    let fields = (0..MAX_TERMS)
        .map(|i| {
            let sort = format!("T{i}");
            declare(&mut env, &sort, DeclKind::Sort);
            format!("Box[{sort}]")
        })
        .collect();
    declare(
        &mut env,
        "Bundle",
        DeclKind::Data(vec![Constructor {
            name: "All".into(),
            fields,
        }]),
    );
    signature(&mut env, "x", &[], "Bundle");
    let x = constant(&env, "x");
    let goal = Term::eq(x.clone(), x);
    assert_eq!(refute(&env, &[], &goal), Err(Failure::Message(LIMIT)));
}
