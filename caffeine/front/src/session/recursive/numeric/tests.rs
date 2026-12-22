use super::*;

fn parameter(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn named(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn application(head: &str, argument: Expr) -> Expr {
    Expr::App(head.into(), vec![argument])
}

fn equals(left: Expr, right: Expr) -> Expr {
    Expr::Eq(Box::new(left), Box::new(right))
}

fn obligation() -> Obligation {
    Obligation {
        theorem: "walk".into(),
        case: None,
        check: None,
        locals: BTreeMap::from([
            ("n".into(), "Int".into()),
            ("m".into(), "Int".into()),
            ("t".into(), "Tree".into()),
        ]),
        globals: Default::default(),
        definitions: Default::default(),
        instances: Vec::new(),
        hypotheses: Default::default(),
        goal: Expr::False,
        original: String::new(),
        signatures: Default::default(),
        reserved: Default::default(),
    }
}

#[test]
fn same_position_offsets_have_priority_and_keep_the_other_arguments() {
    let goal = obligation();
    let params = [
        parameter("n", "Int"),
        parameter("t", "Tree"),
        parameter("m", "Int"),
    ];
    assert_eq!(
        offsets(&goal, &params, &params, 3),
        [
            ["n - 1", "t", "m"],
            ["n + 1", "t", "m"],
            ["n", "t", "m - 1"],
        ]
    );
    let tuples = offsets(&goal, &params, &params, usize::MAX);
    assert!(tuples.iter().any(|tuple| tuple == &["m", "t", "n"]));
    assert!(tuples.len() <= TRIALS + 1);
    assert!(offsets(&goal, &params, &params, 0).is_empty());
}

#[test]
fn written_subterms_come_from_ground_roots_and_never_from_binders_or_globals() {
    let mut goal = obligation();
    for name in ["target", "premise", "instance", "hidden", "global"] {
        goal.signatures
            .insert(name.into(), (vec!["Int".into()], "Int".into()));
    }
    let row = |name| equals(application(name, named("n")), named("$int.2"));
    goal.goal = row("target");
    goal.hypotheses.insert("branch".into(), row("premise"));
    goal.hypotheses.insert(
        "bound".into(),
        Expr::Forall(parameter("n", "Int"), Box::new(row("hidden"))),
    );
    goal.instances
        .push((Default::default(), "ready".into(), vec![row("instance")]));
    goal.globals.insert("uninstantiated".into(), row("global"));
    let params = [parameter("n", "Int")];
    let tuples = offsets(&goal, &params, &params, TRIALS);
    let arguments: Vec<_> = tuples.iter().map(|tuple| tuple[0].as_str()).collect();
    for expected in ["target(n)", "premise(n)", "instance(n)", "2"] {
        assert!(arguments.contains(&expected), "{arguments:?}");
    }
    assert!(!arguments.contains(&"t"));
    for excluded in ["hidden", "global"] {
        assert!(
            !arguments.iter().any(|argument| argument.contains(excluded)),
            "{arguments:?}"
        );
    }
}

#[test]
fn a_missing_local_argument_can_start_from_a_typed_observed_term() {
    let mut goal = obligation();
    goal.signatures
        .insert("read".into(), (vec!["Int".into()], "Item".into()));
    goal.goal = application("read", named("n"));
    let tuples = offsets(
        &goal,
        &[parameter("n", "Int")],
        &[parameter("item", "Item")],
        1,
    );
    assert_eq!(tuples, [["read(n)"]]);
}

#[test]
fn even_rejected_binders_consume_the_visit_limit() {
    let mut goal = obligation();
    goal.signatures
        .insert("last".into(), (vec![], "Int".into()));
    let mut args = vec![Expr::Forall(parameter("j", "Int"), Box::new(Expr::False)); VISITS];
    args.push(named("last"));
    goal.goal = Expr::App("wide".into(), args);
    let params = [parameter("n", "Int")];
    let tuples = offsets(&goal, &params, &params, TRIALS);
    assert!(tuples.iter().flatten().all(|text| !text.contains("last")));
}
