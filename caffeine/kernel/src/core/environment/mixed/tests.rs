use super::super::Env;
use crate::core::Locals;
use crate::syntax::{
    Case, Constructor, Decl, DeclKind, Expr, Param, Pos, Proof, ProofKind, ProofLine, Use,
};

const POS: Pos = Pos { line: 1, column: 1 };
const RANKS: [(&str, &str, &str, &str); 3] = [
    ("$mixed.real", "toReal", "Int", "Real"),
    ("$mixed.floor", "floorToInt", "Real", "Int"),
    ("$mixed.is_integer", "isInt", "Real", "Bool"),
];

fn declaration(name: &str, kind: DeclKind) -> Decl {
    Decl {
        name: name.into(),
        kind,
        pos: POS,
        sort_params: Vec::new(),
    }
}

fn rank(name: &str, inputs: &[&str], output: &str) -> Decl {
    declaration(
        name,
        DeclKind::Function(inputs.iter().map(|s| (*s).into()).collect(), output.into()),
    )
}

fn parameter(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn numeric_sorts() -> [Decl; 2] {
    [
        declaration("Int", DeclKind::Sort),
        declaration("Real", DeclKind::Sort),
    ]
}

fn environment() -> Env {
    let mut env = Env::default();
    for decl in numeric_sorts() {
        env.declare(&decl, |_| false).unwrap();
    }
    env
}

fn app(head: &str, arg: Expr) -> Expr {
    Expr::App(head.into(), vec![arg])
}

#[test]
fn exact_mixed_heads_survive_lowering_and_print_in_source_spelling() {
    let mut env = environment();
    for (head, surface, input, output) in RANKS {
        let locals = Locals::from([("x".into(), input.into())]);
        let expr = app(head, Expr::Name("x".into()));
        assert!(env.lower(&expr, &locals, POS).is_err());
        env.declare(&rank(head, &[input], output), |_| false)
            .unwrap();
        let term = env.lower(&expr, &locals, POS).unwrap();
        assert_eq!(term.sort(), output);
        assert_eq!(term.to_expr(&Default::default()), expr);
        assert_eq!(term.to_string(), format!("{surface}(x)"));
        assert!(
            env.lower(&app(surface, Expr::Name("x".into())), &locals, POS)
                .is_err()
        );
    }
    let expr = app("$mixed.floor", app("$mixed.real", Expr::Name("i".into())));
    let term = env
        .lower(&expr, &Locals::from([("i".into(), "Int".into())]), POS)
        .unwrap();
    assert_eq!(term.sort(), "Int");
    assert_eq!(term.to_expr(&Default::default()), expr);
    assert_eq!(term.to_string(), "floorToInt(toReal(i))");
}

#[test]
fn mixed_ranks_reject_forged_signatures_and_coercions() {
    let mut env = environment();
    for (head, _, input, output) in RANKS {
        let wrong_input = if input == "Int" { "Real" } else { "Int" };
        let wrong_output = if output == "Int" { "Real" } else { "Int" };
        let rank_decl = rank(head, &[input], output);
        let mut generic = rank_decl.clone();
        generic.sort_params.push("A".into());
        for forged in [
            rank(head, &[], output),
            rank(head, &[input, input], output),
            rank(head, &[wrong_input], output),
            rank(head, &[input], wrong_output),
            generic,
            declaration(head, DeclKind::Sort),
        ] {
            assert!(env.declare(&forged, |_| false).is_err(), "{forged:?}");
            assert!(!env.known(head));
        }
        env.declare(&rank_decl, |_| false).unwrap();
        let locals = Locals::from([("a".into(), wrong_input.into())]);
        assert!(
            env.lower(&app(head, Expr::Name("a".into())), &locals, POS)
                .is_err()
        );
        assert!(env.lower(&Expr::Name(head.into()), &locals, POS).is_err());
    }
    for head in ["$mixed", "$mixed.to_real", "$mixed.floor[Int]"] {
        assert!(
            env.declare(&rank(head, &["Int"], "Real"), |_| false)
                .is_err()
        );
    }
}

#[test]
fn mixed_surface_names_are_reserved_in_term_and_sort_roles() {
    let mut env = environment();
    for (_, name, _, _) in RANKS {
        let mut generic = rank("f", &[name], name);
        generic.sort_params.push(name.into());
        let ctor = Constructor {
            name: name.into(),
            fields: Vec::new(),
        };
        for forged in [
            rank(name, &["Int"], "Real"),
            declaration(name, DeclKind::Sort),
            declaration("T", DeclKind::Data(vec![ctor])),
            generic,
        ] {
            assert!(env.declare(&forged, |_| false).is_err(), "{forged:?}");
        }
        let quantifier = Expr::Forall(parameter(name, "Int"), Box::new(truth()));
        assert!(env.lower(&quantifier, &Locals::new(), POS).is_err());
        let locals = Locals::from([(name.into(), "Int".into())]);
        assert!(env.lower(&Expr::Name(name.into()), &locals, POS).is_err());
    }
}

fn truth() -> Expr {
    Expr::Imp(Box::new(Expr::False), Box::new(Expr::False))
}

fn close(lines: Vec<ProofLine>) -> Proof {
    Proof {
        pos: POS,
        kind: ProofKind::Close {
            lines,
            complete: true,
        },
    }
}

fn theorem(params: Vec<Param>, requires: Vec<(String, Expr)>, proof: Proof) -> Decl {
    declaration(
        "example",
        DeclKind::Theorem {
            params,
            requires,
            goal: truth(),
            proof,
        },
    )
}

#[test]
fn checking_and_inspection_reserve_parameters_and_keep_premise_labels() {
    let mut declarations = numeric_sorts().to_vec();
    declarations.push(theorem(
        vec![],
        RANKS
            .iter()
            .map(|(_, name, _, _)| ((*name).into(), truth()))
            .collect(),
        close(vec![]),
    ));
    assert!(crate::check(&declarations, Some("example")).is_ok());
    for (_, name, _, _) in RANKS {
        *declarations.last_mut().unwrap() =
            theorem(vec![parameter(name, "Int")], vec![], close(vec![]));
        for error in [
            crate::check(&declarations, Some("example")).unwrap_err(),
            crate::close_cases(&declarations, "example").unwrap_err(),
        ] {
            assert!(
                error.message.contains("reserved parameter name"),
                "{error:?}"
            );
        }
    }
}

#[test]
fn unused_mixed_names_still_cannot_bind_case_fields_or_witnesses() {
    let [int, _] = numeric_sorts();
    let datatype = declaration(
        "T",
        DeclKind::Data(vec![Constructor {
            name: "Node".into(),
            fields: vec!["Int".into()],
        }]),
    );
    let proof = Proof {
        pos: POS,
        kind: ProofKind::Match {
            var: "t".into(),
            cases: vec![Case {
                pos: POS,
                constructor: "Node".into(),
                fields: vec!["floorToInt".into()],
                hypotheses: vec![],
                proof: close(vec![]),
            }],
            close: false,
        },
    };
    let case_theorem = theorem(vec![parameter("t", "T")], vec![], proof);
    let declarations = [int.clone(), datatype, case_theorem];
    let error = crate::check(&declarations, Some("example")).unwrap_err();
    assert!(error.message.contains("reserved case field"), "{error:?}");

    let all_false = Expr::Forall(parameter("x", "Int"), Box::new(Expr::False));
    let exists = Expr::Imp(Box::new(all_false), Box::new(Expr::False));
    let fact = declaration("witness", DeclKind::Axiom(vec![], exists));
    let uses = ProofLine::Use(Use {
        pos: POS,
        name: "witness".into(),
        args: vec![],
        witnesses: vec!["isInt".into()],
    });
    let declarations = [int, fact, theorem(vec![], vec![], close(vec![uses]))];
    let error = crate::check(&declarations, Some("example")).unwrap_err();
    assert!(error.message.contains("reserved witness name"), "{error:?}");
}
