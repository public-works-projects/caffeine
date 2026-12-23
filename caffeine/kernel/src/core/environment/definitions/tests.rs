use super::*;
use crate::syntax::{Constructor, Equation, Expr};

fn decl(name: &str, kind: DeclKind) -> Decl {
    Decl {
        sort_params: Vec::new(),
        name: name.into(),
        pos: Pos::default(),
        kind,
    }
}

fn constructor(name: &str, fields: &[&str]) -> Constructor {
    Constructor {
        name: name.into(),
        fields: fields.iter().copied().map(String::from).collect(),
    }
}

fn name(value: &str) -> Expr {
    Expr::Name(value.into())
}

fn app(head: &str, args: Vec<Expr>) -> Expr {
    Expr::App(head.into(), args)
}

fn param(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn def(head: &str, params: &[(&str, &str)], clauses: Vec<(Vec<Expr>, Expr)>) -> Decl {
    let params = params
        .iter()
        .map(|(name, sort)| param(name, sort))
        .collect();
    let equations = clauses
        .into_iter()
        .map(|(args, rhs)| Equation {
            pos: Pos::default(),
            lhs: app(head, args),
            rhs,
        })
        .collect();
    decl(head, DeclKind::Def(params, "Bool".into(), equations))
}

fn nat() -> Env {
    let mut env = Env::default();
    let nat = decl(
        "N",
        DeclKind::Data(vec![constructor("Z", &[]), constructor("S", &["N"])]),
    );
    env.declare(&nat, |_| false).unwrap();
    env
}

fn on_successor(head: &str, rhs: Expr) -> Decl {
    def(
        head,
        &[("x", "N")],
        vec![(vec![app("S", vec![name("n")])], rhs)],
    )
}

#[test]
fn mutual_definitions_decrease_at_different_positions_and_sorts() {
    let types = [
        decl(
            "Tree",
            DeclKind::Data(vec![constructor("Node", &["Forest"])]),
        ),
        decl(
            "Forest",
            DeclKind::Data(vec![
                constructor("Empty", &[]),
                constructor("Add", &["Tree", "Forest"]),
            ]),
        ),
    ];
    let mut env = Env::default();
    env.declare_datatypes(&types, |_| false).unwrap();
    let tree = def(
        "treeFn",
        &[("item", "Tree")],
        vec![(
            vec![app("Node", vec![name("children")])],
            app("forestFn", vec![Expr::False, name("children")]),
        )],
    );
    let forest = def(
        "forestFn",
        &[("b", "Bool"), ("items", "Forest")],
        vec![
            (vec![name("flag"), name("Empty")], name("flag")),
            (
                vec![name("flag"), app("Add", vec![name("head"), name("tail")])],
                Expr::Or(
                    Box::new(app("treeFn", vec![name("head")])),
                    Box::new(app("forestFn", vec![name("flag"), name("tail")])),
                ),
            ),
        ],
    );
    let facts = env.declare_defs(&[tree, forest], |_| false).unwrap();
    let labels: Vec<Vec<_>> = facts
        .iter()
        .map(|owner| owner.iter().map(|(label, _)| label.as_str()).collect())
        .collect();
    assert_eq!(
        labels,
        [vec!["treeFn_Node"], vec!["forestFn_Empty", "forestFn_Add"]]
    );
}

#[test]
fn partial_definitions_export_only_supplied_clauses() {
    let mut env = nat();
    let f = on_successor("f", Expr::False);
    let facts = env.declare(&f, |_| false).unwrap();
    assert!(env.known("f"));
    assert_eq!(facts.len(), 1);
    assert_eq!(facts[0].0, "f_S");
}

#[test]
fn a_same_argument_call_needs_a_strict_phase() {
    let mut env = nat();
    let same = || app("S", vec![name("n")]);
    let f = on_successor("f", app("g", vec![same()]));
    let strict = on_successor("g", app("f", vec![name("n")]));
    let weak = on_successor("g", app("f", vec![same()]));
    let message = env
        .declare_defs(&[f.clone(), weak], |_| false)
        .unwrap_err()
        .message;
    assert!(message.contains("strictly decreasing phase"));
    assert!(!env.known("f") && !env.known("g"));
    assert!(env.declare_defs(&[f, strict], |_| false).is_ok());
}

#[test]
fn a_second_call_does_not_hide_a_non_decreasing_cycle() {
    let mut env = nat();
    let f = on_successor(
        "f",
        Expr::Or(
            Box::new(app("g", vec![name("n")])),
            Box::new(app("g", vec![app("S", vec![name("n")])])),
        ),
    );
    let g = on_successor("g", app("f", vec![app("S", vec![name("n")])]));
    assert!(env.declare_defs(&[f, g], |_| false).is_err());
    assert!(!env.known("f") && !env.known("g"));
}

#[test]
fn every_nested_call_is_checked() {
    let mut env = nat();
    let mut f = on_successor("f", app("f", vec![app("f", vec![name("n")])]));
    let DeclKind::Def(_, result, _) = &mut f.kind else {
        unreachable!()
    };
    *result = "N".into();
    assert!(env.declare(&f, |_| false).is_err());
    assert!(!env.known("f"));

    let bound = Expr::Forall(param("y", "N"), Box::new(app("g", vec![name("y")])));
    let f = on_successor("f", bound);
    let g = on_successor("g", app("f", vec![name("n")]));
    assert!(env.declare_defs(&[f, g], |_| false).is_err());
}

#[test]
fn an_acyclic_sibling_reference_needs_no_structural_measure() {
    let mut env = Env::default();
    let f = def("f", &[], vec![(vec![], name("g"))]);
    let g = def("g", &[], vec![(vec![], Expr::False)]);
    let facts = env.declare_defs(&[f, g], |_| false).unwrap();
    assert_eq!(facts[0][0].0, "f_eq");
    assert_eq!(facts[1][0].0, "g_eq");
}

#[test]
fn wrong_or_bound_rhs_application_is_rejected() {
    let mut env = nat();
    let bound = Expr::Forall(param("y", "N"), Box::new(app("y", vec![name("n")])));
    let f = on_successor("f", bound);
    assert!(
        env.declare(&f, |_| false)
            .unwrap_err()
            .message
            .contains("cannot be applied")
    );
    let f = on_successor("f", Expr::Forall(param("g", "N"), Box::new(Expr::False)));
    let g = on_successor("g", Expr::False);
    assert!(env.declare_defs(&[f, g], |_| false).is_err());
}

#[test]
fn overlap_or_export_collision_does_not_publish_a_group() {
    let mut env = nat();
    let f = on_successor("f", Expr::False);
    let mut overlap = f.clone();
    let DeclKind::Def(_, _, equations) = &mut overlap.kind else {
        unreachable!()
    };
    equations.push(equations[0].clone());
    assert!(
        env.declare_defs(&[on_successor("g", Expr::False), overlap], |_| false)
            .is_err()
    );
    assert!(!env.known("f") && !env.known("g"));

    let other = on_successor("f_S", Expr::False);
    assert!(
        env.declare_defs(&[f.clone(), other], |_| false)
            .unwrap_err()
            .message
            .contains("derived spec 'f_S'")
    );
    assert!(!env.known("f") && !env.known("f_S"));
    assert!(env.declare_defs(&[f], |name| name == "f_S").is_err());
    assert!(!env.known("f"));
}
