use super::*;

fn scheme(name: &str, params: &[&str], constructors: Vec<Constructor>) -> Decl {
    Decl {
        sort_params: params.iter().map(|p| (*p).into()).collect(),
        ..datatype(name, constructors)
    }
}

fn list() -> Decl {
    scheme(
        "List",
        &["A"],
        vec![
            constructor("Nil", &[]),
            constructor("Cons", &["A", "List[A]"]),
        ],
    )
}

#[test]
fn adjacent_list_and_tree_share_one_concrete_carrier() {
    let group = [
        list(),
        datatype("Tree", vec![constructor("Node", &["List[Tree]"])]),
    ];
    let mut env = Env::default();
    env.declare_datatypes(&group, |_| false).unwrap();
    assert!(env.known("List") && !env.is_sort("List"));
    assert!(env.is_datatype("List[Tree]") && env.is_datatype("List[Bool]"));
    assert!(env.constructors("List").is_none());
    assert!(env.constructors("List[Missing]").is_none());
    assert!(env.constructors("List[Tree,Bool]").is_none());
    assert_eq!(
        env.constructors("List[Tree]").unwrap().as_ref(),
        [
            constructor("Nil[Tree]", &[]),
            constructor("Cons[Tree]", &["Tree", "List[Tree]"]),
        ]
    );
    let node = |head| app("Node", vec![name(head)]);
    let locals = Locals::new();
    assert_eq!(
        env.lower(&node("Nil[Tree]"), &locals, POS).unwrap().sort(),
        "Tree"
    );
    assert!(env.lower(&node("Nil[Bool]"), &locals, POS).is_err());
    assert!(env.lower(&node("Nil"), &locals, POS).is_err());
    let ite = app(
        "$ite",
        vec![Expr::False, name("Nil[Tree]"), name("Nil[Tree]")],
    );
    assert_eq!(env.lower(&ite, &locals, POS).unwrap().sort(), "List[Tree]");
    assert_eq!(
        env.applied_rank("Cons[Tree]"),
        Some((
            vec!["Tree".into(), "List[Tree]".into()],
            "List[Tree]".into()
        )),
    );
}

#[test]
fn an_old_box_head_cannot_seed_a_new_recursive_carrier() {
    let boxed = scheme("Box", &["X"], vec![constructor("Pack", &["X"])]);
    let node = constructor("Node", &["Box[Tree]"]);
    let tree = datatype("Tree", vec![node.clone()]);
    let mut env = Env::default();
    assert!(
        env.declare_datatypes(&[boxed.clone(), tree.clone()], |_| false)
            .is_err()
    );
    for name in ["Box", "Pack", "Tree", "Node"] {
        assert!(!env.known(name), "{name}");
    }
    env.declare_datatypes(&[boxed], |_| false).unwrap();
    let error = env.declare_datatypes(&[tree], |_| false).unwrap_err();
    assert!(
        error
            .message
            .contains("Tree` has no finite constructor inhabitant")
    );
    assert!(!env.is_sort("Box[Tree]"));
    let seeded = datatype("Tree", vec![node, constructor("Leaf", &[])]);
    env.declare_datatypes(&[seeded], |_| false).unwrap();
    assert!(env.is_sort("Box[Tree]"));
}

#[test]
fn mutually_recursive_templates_allow_alpha_renamed_formals() {
    let twig = scheme("Twig", &["X"], vec![constructor("Branch", &["Grove[X]"])]);
    let grove = scheme(
        "Grove",
        &["Y"],
        vec![
            constructor("Empty", &[]),
            constructor("Grow", &["Y", "Twig[Y]", "Grove[Y]"]),
        ],
    );
    let mut env = Env::default();
    env.declare_datatypes(&[twig, grove], |_| false).unwrap();
    assert_eq!(
        env.constructors("Grove[Bool]").unwrap()[1],
        constructor("Grow[Bool]", &["Bool", "Twig[Bool]", "Grove[Bool]"]),
    );
}

#[test]
fn nonuniform_recursion_and_formal_collisions_do_not_publish_templates() {
    let bush = scheme(
        "Bush",
        &["A"],
        vec![
            constructor("Seed", &[]),
            constructor("Bend", &["Bush[Bush[A]]"]),
        ],
    );
    let mut env = Env::default();
    let error = env.declare_datatypes(&[bush], |_| false).unwrap_err();
    assert!(error.message.contains("nonuniform recursive datatype"));
    let collision = datatype("Tree", vec![constructor("A", &[])]);
    assert!(
        env.declare_datatypes(&[list(), collision], |_| false)
            .is_err()
    );
    assert!(!env.known("List") && !env.known("Bush") && !env.known("Seed"));
}

#[test]
fn expanding_even_an_unneeded_constructor_is_subject_to_the_sort_budget() {
    let pair = scheme("Pair", &["X", "Y"], vec![constructor("Both", &["X", "Y"])]);
    let wrapper = scheme("Wrap", &["A"], vec![constructor("Wrapped", &["Pair[A,A]"])]);
    let long = "T".repeat(2200);
    let applied = format!("Wrap[{long}]");
    let tree = datatype(
        &long,
        vec![constructor("Leaf", &[]), constructor("Node", &[&applied])],
    );
    let mut env = Env::default();
    env.declare_datatypes(&[pair, wrapper], |_| false).unwrap();
    let error = env.declare_datatypes(&[tree], |_| false).unwrap_err();
    assert!(error.message.contains("nested datatype expansion limit"));
    assert!(!env.known("Leaf") && !env.known(&long));
    let opaque = Decl {
        pos: POS,
        name: long,
        sort_params: vec![],
        kind: DeclKind::Sort,
    };
    env.declare(&opaque, |_| false).unwrap();
    assert!(env.is_datatype(&applied));
    assert!(env.constructors(&applied).is_none());
}

#[test]
fn function_rank_substitution_reaches_nested_sort_arguments() {
    let mut env = Env::default();
    env.declare_datatypes(&[list()], |_| false).unwrap();
    let decl = Decl {
        pos: POS,
        name: "wrap".into(),
        sort_params: vec!["T".into()],
        kind: DeclKind::Function(vec!["List[T]".into()], "List[List[T]]".into()),
    };
    env.declare(&decl, |_| false).unwrap();
    let value = app("wrap[Bool]", vec![name("Nil[Bool]")]);
    assert_eq!(
        env.lower(&value, &Locals::new(), POS).unwrap().sort(),
        "List[List[Bool]]"
    );
}

#[test]
fn a_generic_template_can_use_a_concrete_sort_from_the_same_transaction() {
    let color = datatype(
        "Color",
        vec![constructor("Red", &[]), constructor("Blue", &[])],
    );
    let pair = scheme("Pair", &["T"], vec![constructor("Mk", &["T", "Color"])]);
    let mut env = Env::default();
    env.declare_datatypes(&[pair, color], |_| false).unwrap();
    assert_eq!(
        env.constructors("Pair[Bool]").unwrap()[0],
        constructor("Mk[Bool]", &["Bool", "Color"]),
    );
}

#[test]
fn a_recursive_component_with_different_sort_arities_is_rejected_atomically() {
    let plain = datatype(
        "Plain",
        vec![
            constructor("Base", &[]),
            constructor("Via", &["Wrap[Bool]"]),
        ],
    );
    let wrap = scheme("Wrap", &["T"], vec![constructor("Back", &["T", "Plain"])]);
    let mut env = Env::default();
    let error = env
        .declare_datatypes(&[plain, wrap], |_| false)
        .unwrap_err();
    assert!(error.message.contains("uniform sort arity"));
    for name in ["Plain", "Wrap", "Base", "Via", "Back"] {
        assert!(!env.known(name), "{name}");
    }
}
