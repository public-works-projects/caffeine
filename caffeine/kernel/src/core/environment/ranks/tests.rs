use super::*;
use crate::core::{Kind, Locals};
use crate::syntax::{DeclKind, Expr, Param};

const POS: Pos = Pos { line: 1, column: 1 };

fn decl(name: &str, params: &[&str], kind: DeclKind) -> Decl {
    Decl {
        name: name.into(),
        sort_params: params.iter().map(|s| (*s).into()).collect(),
        kind,
        pos: POS,
    }
}

fn rank(name: &str, params: &[&str], inputs: &[&str], output: &str) -> Decl {
    decl(
        name,
        params,
        DeclKind::Function(inputs.iter().map(|s| (*s).into()).collect(), output.into()),
    )
}

fn name(n: &str) -> Expr {
    Expr::Name(n.into())
}

fn app(n: &str, args: &[&str]) -> Expr {
    Expr::App(n.into(), args.iter().map(|arg| name(arg)).collect())
}

fn forall(n: &str, sort: &str, body: Expr) -> Expr {
    Expr::Forall(
        Param {
            name: n.into(),
            sort: sort.into(),
        },
        Box::new(body),
    )
}

fn env(decls: &[Decl]) -> Env {
    let mut out = Env::default();
    for decl in decls {
        out.declare(decl, |_| false).unwrap();
    }
    out
}

#[test]
fn exact_tuples_preserve_heads_and_specialize_all_parts_of_the_rank() {
    let mut env = env(&[
        decl("A", &[], DeclKind::Sort),
        decl("B", &[], DeclKind::Sort),
        rank("join", &["X", "Y"], &["Y", "X"], "Y"),
    ]);
    let locals = Locals::from([("a".into(), "A".into()), ("b".into(), "B".into())]);
    let term = env
        .lower(&app("join[A,B]", &["b", "a"]), &locals, POS)
        .unwrap();
    assert_eq!(term.sort(), "B");
    assert!(matches!(term.kind(), Kind::App(head, _) if head == "join[A,B]"));
    assert_eq!(
        env.applied_rank("join[A,B]"),
        Some((vec!["B".into(), "A".into()], "B".into()))
    );
    assert_eq!(
        env.signatures()["join"],
        (vec!["Y".into(), "X".into()], "Y".into())
    );
    assert!(
        env.lower(&app("join[A,A]", &["a", "a"]), &locals, POS)
            .is_ok()
    );
    assert!(
        env.lower(&app("join[A,B]", &["a", "b"]), &locals, POS)
            .is_err()
    );
    assert!(env.lower(&app("join[A,B]", &["b"]), &locals, POS).is_err());
    for head in [
        "join",
        "join[A]",
        "join[A,B,A]",
        "join[A,Z]",
        "join[A[B],A]",
        "join[A, B]",
        "join[A,B][A]",
    ] {
        assert!(
            env.lower(&app(head, &["b", "a"]), &locals, POS).is_err(),
            "{head}"
        );
        assert!(env.applied_rank(head).is_none(), "{head}");
    }
    env.set_rigids(&["X".into(), "Y".into()]);
    assert_eq!(
        env.applied_rank("join[Y,X]"),
        Some((vec!["X".into(), "Y".into()], "X".into())),
    );
}

#[test]
fn constants_and_predicates_specialize_at_bool_and_at_active_rigids() {
    let mut env = env(&[
        rank("sample", &["X"], &[], "X"),
        rank("ready", &["X"], &["X"], BOOL),
    ]);
    env.set_rigids(&["T".into(), "U".into()]);
    assert!(env.is_sort("T") && env.known("U"));
    assert_eq!(env.rigids(), ["T", "U"]);
    assert!(env.names().any(|name| name == "U"));
    for ty in [BOOL, "T", "U"] {
        let value = env
            .lower(&name(&format!("sample[{ty}]")), &Locals::new(), POS)
            .unwrap();
        assert_eq!(value.sort(), ty);
        let expression = forall("v", ty, app(&format!("ready[{ty}]"), &["v"]));
        assert!(env.lower(&expression, &Locals::new(), POS).is_ok());
    }
    let locals = Locals::from([("a".into(), "T".into()), ("b".into(), "T".into())]);
    let ite = Expr::App("$ite".into(), vec![Expr::False, name("a"), name("b")]);
    let conditional = env.lower(&ite, &locals, POS).unwrap();
    assert_eq!(conditional.sort(), "T");
    assert!(matches!(conditional.kind(), Kind::App(head, _) if head == "$ite.T"));
    assert_eq!(
        env.applied_rank("$ite.T"),
        Some((vec![BOOL.into(), "T".into(), "T".into()], "T".into()))
    );
    env.set_rigids(&["V".into()]);
    assert!(!env.known("T") && env.known("V"));
    assert!(env.applied_rank("$ite.T").is_none());
    assert!(env.lower(&name("sample[T]"), &Locals::new(), POS).is_err());
    assert!(env.lower(&ite, &locals, POS).is_err());
}

#[test]
fn admission_rejects_malformed_and_escaping_ranks_atomically() {
    let mut env = env(&[
        decl("A", &[], DeclKind::Sort),
        decl("Int", &[], DeclKind::Sort),
    ]);
    env.set_rigids(&["R".into()]);
    for forged in [
        rank("bad", &["X"], &["Y"], "X"),
        rank("bad", &["X"], &["X"], "Y"),
        rank("bad", &["X"], &["X"], "R"),
        rank("bad", &["X", "Y"], &["X"], "X"),
        rank("bad", &["X", "X"], &["X"], "X"),
        rank("bad", &["Bool"], &["Bool"], "Bool"),
        rank("bad", &["Int"], &["Int"], "Int"),
        rank("bad", &["A"], &["A"], "A"),
        rank("bad", &["bad"], &["bad"], "bad"),
        rank("bad", &["X[A]"], &["X[A]"], "X[A]"),
        rank("bad[A]", &[], &["A"], "A"),
        rank("$ite.Int", &["X"], &[BOOL, "Int", "Int"], "Int"),
        rank("$int.add", &["X"], &["Int", "Int"], "Int"),
    ] {
        assert!(env.declare(&forged, |_| false).is_err(), "{forged:?}");
        assert!(!env.known(&forged.name), "{forged:?}");
    }
    env.declare(&rank("bad", &["X"], &["X"], "X"), |_| false)
        .unwrap();
    assert!(env.applied_rank("bad[A]").is_some());
    env.declare(&rank("$int.add", &[], &["Int", "Int"], "Int"), |_| false)
        .unwrap();
    assert!(env.applied_rank("$int.add[Int]").is_none());
    env.declare(&rank("mono", &[], &[], "A"), |_| false)
        .unwrap();
    assert!(env.lower(&name("mono[A]"), &Locals::new(), POS).is_err());
}

#[test]
fn bracketed_names_cannot_become_term_binders_or_forged_locals() {
    let env = env(&[decl("A", &[], DeclKind::Sort)]);
    let body = forall("f[A]", "A", Expr::False);
    assert!(
        env.lower(&body, &Locals::new(), POS)
            .unwrap_err()
            .message
            .contains("invalid binder")
    );
    let locals = Locals::from([("f[A]".into(), "A".into())]);
    assert!(
        env.lower(&name("f[A]"), &locals, POS)
            .unwrap_err()
            .message
            .contains("invalid local")
    );
}
