use super::*;
use crate::core::{Locals, ground};
use crate::syntax::{Expr, Param, Proof, ProofKind};
use crate::{check, close_cases};

const POS: Pos = Pos { line: 1, column: 1 };

fn constructor(name: &str, fields: &[&str]) -> Constructor {
    Constructor {
        name: name.into(),
        fields: fields.iter().map(|name| (*name).into()).collect(),
    }
}

fn datatype(name: &str, constructors: Vec<Constructor>) -> Decl {
    Decl {
        sort_params: Vec::new(),
        pos: POS,
        name: name.into(),
        kind: DeclKind::Data(constructors),
    }
}

fn tree_and_forest() -> [Decl; 2] {
    [
        datatype("Tree", vec![constructor("Node", &["Forest"])]),
        datatype(
            "Forest",
            vec![
                constructor("Empty", &[]),
                constructor("Add", &["Tree", "Forest"]),
            ],
        ),
    ]
}

fn name(symbol: &str) -> Expr {
    Expr::Name(symbol.into())
}

fn app(symbol: &str, args: Vec<Expr>) -> Expr {
    Expr::App(symbol.into(), args)
}

fn equal(left: Expr, right: Expr) -> Expr {
    Expr::Eq(Box::new(left), Box::new(right))
}

#[test]
fn a_base_constructor_seeds_a_mutual_group_in_either_order() {
    let mut declarations = tree_and_forest();
    for _ in 0..2 {
        let mut env = Env::default();
        env.declare_datatypes(&declarations, |_| false).unwrap();
        let tree = app("Node", vec![name("Empty")]);
        let forest = app("Add", vec![tree, name("Empty")]);
        assert_eq!(
            env.lower(&forest, &Locals::new(), POS).unwrap().sort(),
            "Forest"
        );
        declarations.swap(0, 1);
    }
}

#[test]
fn old_nonempty_sorts_supply_fields_without_named_values() {
    let mut env = Env::default();
    let old = Decl {
        sort_params: Vec::new(),
        pos: POS,
        name: "Old".into(),
        kind: DeclKind::Sort,
    };
    env.declare(&old, |_| false).unwrap();
    let group = [
        datatype("A", vec![constructor("FromB", &["B"])]),
        datatype(
            "B",
            vec![constructor("Base", &["Old"]), constructor("FromA", &["A"])],
        ),
    ];
    env.declare_datatypes(&group, |_| false).unwrap();
    assert!(env.is_sort("A") && env.is_sort("B"));
}

#[test]
fn seedless_cycles_and_constructors_with_uninhabited_fields_are_rejected() {
    let seedless = [
        datatype("A", vec![constructor("FromB", &["B"])]),
        datatype("B", vec![constructor("FromA", &["A"])]),
    ];
    let only_one_seed = [
        datatype("A", vec![constructor("Seed", &[])]),
        datatype("B", vec![constructor("Both", &["A", "B"])]),
    ];
    for (group, missing) in [(seedless, "A"), (only_one_seed, "B")] {
        let mut env = Env::default();
        let error = env.declare_datatypes(&group, |_| false).unwrap_err();
        assert!(error.message.contains(&format!(
            "datatype `{missing}` has no finite constructor inhabitant"
        )));
        assert!(!env.is_sort("A") && !env.is_sort("B"));
        assert!(env.signatures().is_empty());
    }
}

#[test]
fn all_repeated_fields_are_counted_when_their_sort_becomes_inhabited() {
    let group = [
        datatype("A", vec![constructor("Seed", &[])]),
        datatype("B", vec![constructor("Two", &["A", "A"])]),
        datatype("C", vec![constructor("One", &["B"])]),
    ];
    let mut env = Env::default();
    env.declare_datatypes(&group, |_| false).unwrap();
    assert!(env.is_sort("C"));
}

#[test]
fn late_namespace_failures_leave_the_entire_group_undeclared() {
    let mut env = Env::default();
    let group = tree_and_forest();
    let error = env
        .declare_datatypes(&group, |name| name == "Add")
        .unwrap_err();
    assert!(error.message.contains("duplicate declaration 'Add'"));
    assert!(!env.known("Tree") && !env.known("Forest") && !env.known("Node"));
    let mut unknown_field = group.clone();
    unknown_field[1] = datatype("Forest", vec![constructor("Invalid", &["Missing"])]);
    let error = env
        .declare_datatypes(&unknown_field, |_| false)
        .unwrap_err();
    assert!(error.message.contains("unknown sort `Missing`"));
    assert!(!env.known("Node"));
    env.declare_datatypes(&group, |_| false).unwrap();
    let clash = [datatype("Tree", vec![constructor("Fresh", &[])])];
    assert!(env.declare_datatypes(&clash, |_| false).is_err());
    assert!(!env.known("Fresh"));
}

#[test]
fn rejects_duplicate_sorts_and_constructor_names_across_members() {
    let group = [
        datatype("A", vec![constructor("First", &[])]),
        datatype("A", vec![constructor("Second", &[])]),
    ];
    let mut env = Env::default();
    assert!(
        env.declare_datatypes(&group, |_| false)
            .unwrap_err()
            .message
            .contains("duplicate declaration 'A'")
    );
    for name in ["First", "A", "B"] {
        let group = [
            group[0].clone(),
            datatype("B", vec![constructor(name, &[])]),
        ];
        assert!(
            env.declare_datatypes(&group, |_| false)
                .unwrap_err()
                .message
                .contains("duplicate constructor")
        );
        assert!(!env.known("A") && !env.known("First"));
    }
}

#[test]
fn existing_ground_rules_check_reflexivity_and_detect_cross_sort_cycles() {
    let mut env = Env::default();
    env.declare_datatypes(&tree_and_forest(), |_| false)
        .unwrap();
    let locals = Locals::from([("t".into(), "Tree".into()), ("f".into(), "Forest".into())]);
    let lower = |expr| env.lower(&expr, &locals, POS).unwrap();
    assert_eq!(
        ground::refute(&env, &[], &lower(equal(name("t"), name("t")))),
        Ok(())
    );
    let to_forest = lower(equal(name("t"), app("Node", vec![name("f")])));
    let to_tree = lower(equal(name("f"), app("Add", vec![name("t"), name("Empty")])));
    let falsehood = lower(Expr::False);
    assert!(ground::refute(&env, std::slice::from_ref(&to_forest), &falsehood).is_err());
    assert_eq!(
        ground::refute(&env, &[to_forest, to_tree], &falsehood),
        Ok(())
    );
}

#[test]
fn checking_and_inspection_admit_the_same_consecutive_group() {
    let mut source = tree_and_forest().to_vec();
    source.push(Decl {
        sort_params: Vec::new(),
        pos: POS,
        name: "identity".into(),
        kind: DeclKind::Theorem {
            params: vec![Param {
                name: "item".into(),
                sort: "Tree".into(),
            }],
            requires: vec![],
            goal: equal(name("item"), name("item")),
            proof: Proof {
                pos: POS,
                kind: ProofKind::Close {
                    lines: vec![],
                    complete: true,
                },
            },
        },
    });
    assert!(check(&source, Some("identity")).is_ok());
    let cases = close_cases(&source, "identity").unwrap();
    assert!(cases[0].open.is_none());
    assert_eq!(cases[0].goal.signatures["Node"].0, ["Forest"]);

    source.insert(
        1,
        Decl {
            sort_params: Vec::new(),
            pos: POS,
            name: "Divider".into(),
            kind: DeclKind::Sort,
        },
    );
    let checked = check(&source, Some("identity")).unwrap_err();
    let inspected = close_cases(&source, "identity").unwrap_err();
    assert!(checked.message.contains("unknown sort `Forest`"));
    assert_eq!(checked.message, inspected.message);
}

mod parameters;
