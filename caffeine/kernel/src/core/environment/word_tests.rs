use super::*;
use crate::core::Locals;
use crate::syntax::{Expr, Param};

const POS: Pos = Pos { line: 1, column: 1 };

fn declaration(name: &str, kind: DeclKind) -> Decl {
    Decl {
        name: name.into(),
        kind,
        pos: POS,
        sort_params: Vec::new(),
    }
}

fn app(name: &str, arguments: &[&str]) -> Expr {
    Expr::App(
        name.into(),
        arguments
            .iter()
            .map(|arg| Expr::Name((*arg).into()))
            .collect(),
    )
}

#[test]
fn word_literals_check_boundaries_and_preserve_canonical_readback() {
    let env = Env::default();
    for (width, value) in [(1, 1), (8, 255), (32, 4_294_967_295), (64, u64::MAX)] {
        let head = format!("$word.{width}.{value}");
        assert_eq!(word::literal(&head), Some((width, value)));
        let expr = Expr::Name(head);
        let term = env.lower(&expr, &Locals::new(), POS).unwrap();
        assert_eq!(term.sort(), format!("Word[{width}]"));
        assert_eq!(term.to_string(), format!("word({width}, {value})"));
        assert_eq!(term.to_expr(&BTreeSet::new()), expr);
    }
    for bad in [
        "$word.0.0",
        "$word.01.0",
        "$word.65.0",
        "$word.1.2",
        "$word.8.256",
        "$word.64.18446744073709551616",
        "$word.8.00",
        "$word.8.+1",
        "$word.8.-1",
        "$word.8.1.0",
    ] {
        assert!(word::literal(bad).is_none(), "{bad}");
        assert!(
            env.lower(&Expr::Name(bad.into()), &Locals::new(), POS)
                .is_err(),
            "{bad}"
        );
    }
    assert!(
        env.lower(&app("$word.8.0", &["$word.8.1"]), &Locals::new(), POS)
            .is_err()
    );
    assert!(env.signatures().is_empty());
}

#[test]
fn word_operators_keep_exact_heads_and_require_two_equal_word_widths() {
    let mut env = Env::default();
    env.declare(&declaration("Int", DeclKind::Sort), |_| false)
        .unwrap();
    let locals = Locals::from([("n".into(), "Int".into()), ("x".into(), "Word[8]".into())]);
    for (source, output) in [
        ("wordAdd", "Word[8]"),
        ("wordSub", "Word[8]"),
        ("wordUlt", BOOL),
        ("wordSlt", BOOL),
        ("wordUle", BOOL),
        ("wordSle", BOOL),
        ("wordUaddo", BOOL),
        ("wordSaddo", BOOL),
        ("wordUsubo", BOOL),
        ("wordSsubo", BOOL),
    ] {
        let head = word::rank(source).unwrap();
        assert_eq!(word::operator(head), Some(source));
        let expr = app(head, &["x", "$word.8.0"]);
        let term = env.lower(&expr, &locals, POS).unwrap();
        assert_eq!(term.sort(), output);
        assert_eq!(term.to_expr(&BTreeSet::new()), expr);
        assert_eq!(term.to_string(), format!("{source}(x, word(8, 0))"));
        for args in [
            &["x"][..],
            &["x", "n"],
            &["x", "$word.32.0"],
            &["x", "$word.8.0", "x"],
        ] {
            assert!(
                env.lower(&app(head, args), &locals, POS).is_err(),
                "{source} {args:?}"
            );
        }
    }
    let cross_width = Expr::Eq(
        Box::new(Expr::Name("$word.1.0".into())),
        Box::new(Expr::Name("$word.8.0".into())),
    );
    assert!(env.lower(&cross_width, &locals, POS).is_err());
}

#[test]
fn word_leaf_types_work_in_specialized_user_ranks_and_datatype_fields() {
    let mut env = Env::default();
    let mut boxed = declaration(
        "Box",
        DeclKind::Data(vec![Constructor {
            name: "Pack".into(),
            fields: vec!["A".into(), "Word[8]".into()],
        }]),
    );
    boxed.sort_params.push("A".into());
    env.declare(&boxed, |_| false).unwrap();
    assert!(env.is_sort("Box[Box[Word[1]]]"));
    assert!(!env.is_sort("Box[8]"));
    assert!(!env.is_sort("Box[Word[65]]"));
    let term = env
        .lower(
            &app("Pack[Word[64]]", &["$word.64.12", "$word.8.13"]),
            &Locals::new(),
            POS,
        )
        .unwrap();
    assert_eq!(term.sort(), "Box[Word[64]]");
    let constructors = env.constructors("Box[Word[64]]").unwrap();
    assert_eq!(constructors[0].fields, ["Word[64]", "Word[8]"]);
    let mono = declaration(
        "Record",
        DeclKind::Data(vec![Constructor {
            name: "Entry".into(),
            fields: vec!["Box[Word[8]]".into(), "Word[32]".into()],
        }]),
    );
    env.declare(&mono, |_| false).unwrap();
    let conditional = Expr::App(
        "$ite".into(),
        vec![
            Expr::False,
            Expr::Name("$word.8.1".into()),
            Expr::Name("$word.8.2".into()),
        ],
    );
    assert_eq!(
        env.lower(&conditional, &Locals::new(), POS).unwrap().sort(),
        "Word[8]"
    );
}

#[test]
fn word_names_cannot_be_forged_as_sorts_terms_constructors_or_formals() {
    let mut env = Env::default();
    assert!(
        env.declare(&declaration("8", DeclKind::Sort), |_| false)
            .is_err()
    );
    for name in [
        "Word",
        "Word[8]",
        "Word[65]",
        "word",
        "wordAdd",
        "$word.add",
        "$word.8.1",
    ] {
        let constructor = Constructor {
            name: name.into(),
            fields: vec![],
        };
        for forged in [
            declaration(name, DeclKind::Sort),
            declaration(
                name,
                DeclKind::Function(vec!["Word[8]".into(); 2], "Word[8]".into()),
            ),
            declaration("X", DeclKind::Data(vec![constructor])),
        ] {
            assert!(env.declare(&forged, |_| false).is_err(), "{forged:?}");
        }
        let binder = Param {
            name: name.into(),
            sort: "Word[8]".into(),
        };
        let quantifier = Expr::Forall(binder.clone(), Box::new(Expr::False));
        assert!(env.lower(&quantifier, &Locals::new(), POS).is_err());
        let fact = declaration("p", DeclKind::Axiom(vec![binder], Expr::False));
        let error = crate::check(&[fact], None).unwrap_err();
        assert!(error.message.contains("reserved parameter"), "{error:?}");
    }
    let mut generic = declaration(
        "f",
        DeclKind::Function(vec!["wordAdd".into()], "wordAdd".into()),
    );
    generic.sort_params.push("wordAdd".into());
    assert!(env.declare(&generic, |_| false).is_err());
}
