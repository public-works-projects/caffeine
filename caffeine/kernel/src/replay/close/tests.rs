use crate::syntax::{Decl, DeclKind, Equation, Expr, Param, Pos, Proof, ProofKind, Use};
use crate::{check, close_cases};

const POS: Pos = Pos { line: 1, column: 1 };

fn decl(name: &str, kind: DeclKind) -> Decl {
    Decl {
        name: name.into(),
        pos: POS,
        kind,
    }
}

fn param(name: &str) -> Param {
    Param {
        name: name.into(),
        sort: "A".into(),
    }
}

fn name(value: &str) -> Expr {
    Expr::Name(value.into())
}

fn app(value: &str, args: Vec<Expr>) -> Expr {
    Expr::App(value.into(), args)
}

fn imp(left: Expr, right: Expr) -> Expr {
    Expr::Imp(Box::new(left), Box::new(right))
}

fn all(var: &str, body: Expr) -> Expr {
    Expr::Forall(param(var), Box::new(body))
}

fn predicate(symbol: &str) -> Decl {
    decl(symbol, DeclKind::Function(vec!["A".into()], "Bool".into()))
}

fn use_with(fact: &str, args: &[&str], witnesses: &[&str]) -> Use {
    Use {
        pos: POS,
        name: fact.into(),
        args: args.iter().map(|arg| name(arg)).collect(),
        witnesses: witnesses.iter().map(|witness| (*witness).into()).collect(),
    }
}

fn theorem(premises: Vec<(&str, Expr)>, goal: Expr, uses: Vec<Use>, complete: bool) -> Decl {
    decl(
        "target",
        DeclKind::Theorem {
            params: vec![param("a")],
            requires: premises
                .into_iter()
                .map(|(label, formula)| (label.into(), formula))
                .collect(),
            goal,
            proof: Proof {
                pos: POS,
                kind: ProofKind::Close { uses, complete },
            },
        },
    )
}

fn predicate_on(symbol: &str, variable: &str) -> Expr {
    app(symbol, vec![name(variable)])
}

fn guarded(uses: Vec<Use>, complete: bool) -> Vec<Decl> {
    let source = predicate_on("P", "x");
    let target = predicate_on("Q", "x");
    let h = imp(all("x", imp(source.clone(), target.clone())), name("E"));
    vec![
        decl("A", DeclKind::Sort),
        predicate("P"),
        predicate("Q"),
        decl("E", DeclKind::Function(vec![], "Bool".into())),
        decl(
            "law",
            DeclKind::Axiom(vec![param("x")], imp(source, target)),
        ),
        theorem(vec![("h", h)], name("E"), uses, complete),
    ]
}

#[test]
fn replay_and_inspection_agree_across_repetition_and_failed_attempts() {
    let h = use_with("h", &[], &["w"]);
    let law = use_with("law", &["w"], &[]);
    let closed = guarded(vec![h.clone(), law.clone()], true);
    let open = guarded(vec![h.clone()], true);
    let missing = guarded(vec![h, law], false);
    for (source, expected) in [
        (&closed, None),
        (&open, Some("assignment")),
        (&missing, Some("missing close")),
        (&closed, None),
    ] {
        let case = &close_cases(source, "target").unwrap()[0];
        assert_eq!(case.open.is_none(), expected.is_none());
        match expected {
            None => {
                let report = &check(source, Some("target")).unwrap()[0];
                assert_eq!(report.direct, ["law"]);
                assert!(!report.statement.contains("w"));
            }
            Some(fragment) => {
                let issue = check(source, Some("target")).unwrap_err().message;
                let open = case.open.as_ref().unwrap();
                assert!(open.contains(fragment), "{open}");
                assert!(issue.contains(open), "{issue}");
            }
        }
    }
    let baseline = &close_cases(&closed, "target").unwrap()[0].goal;
    let edited = &close_cases(&open, "target").unwrap()[0].goal;
    assert_eq!(baseline.locals, edited.locals);
    assert_eq!(baseline.hypotheses, edited.hypotheses);
    assert_eq!(baseline.goal, edited.goal);
    assert!(!baseline.locals.contains_key("w"));
}

#[test]
fn witness_names_are_local_fresh_and_available_only_after_their_use() {
    let h = use_with("h", &[], &["w"]);
    let law = use_with("law", &["w"], &[]);
    let collisions = [
        (vec![law, h.clone()], "unknown term"),
        (vec![h.clone(), h], "already in scope"),
        (vec![use_with("h", &[], &["a"])], "already in scope"),
        (vec![use_with("h", &[], &[])], "missing fresh witness"),
        (vec![use_with("h", &[], &["w", "z"])], "unexpected witness"),
    ];
    for (uses, expected) in collisions {
        let input = guarded(uses, true);
        let inspect = close_cases(&input, "target").unwrap_err().message;
        assert!(inspect.contains(expected), "{inspect}");
        assert_eq!(check(&input, Some("target")).unwrap_err().message, inspect);
    }
}

#[test]
fn witness_rejects_retained_universals_and_opaque_polarity() {
    let ex = imp(
        all("x", imp(predicate_on("P", "x"), Expr::False)),
        Expr::False,
    );
    let formulas = [
        (
            Expr::Or(Box::new(Expr::False), Box::new(all("y", ex.clone()))),
            "retained universal",
        ),
        (
            Expr::Eq(Box::new(ex), Box::new(Expr::False)),
            "supported witness polarity",
        ),
    ];
    for (formula, expected) in formulas {
        let source = [
            decl("A", DeclKind::Sort),
            predicate("P"),
            theorem(
                vec![("h", formula)],
                Expr::False,
                vec![use_with("h", &[], &["w"])],
                true,
            ),
        ];
        let issue = close_cases(&source, "target").unwrap_err().message;
        assert!(issue.contains(expected), "{issue}");
    }
}

#[test]
fn positive_existential_can_supply_a_source_instance_witness() {
    let body = predicate_on("P", "x");
    let ex = imp(all("x", imp(body.clone(), Expr::False)), Expr::False);
    let source = [
        decl("A", DeclKind::Sort),
        predicate("P"),
        decl(
            "none",
            DeclKind::Axiom(vec![param("x")], imp(body, Expr::False)),
        ),
        theorem(
            vec![("h", ex)],
            Expr::False,
            vec![use_with("h", &[], &["w"]), use_with("none", &["w"], &[])],
            true,
        ),
    ];
    assert!(close_cases(&source, "target").unwrap()[0].open.is_none());
    assert_eq!(check(&source, Some("target")).unwrap()[0].direct, ["none"]);
}

#[test]
fn the_trace_reduces_outer_calls_first_and_includes_use_arguments() {
    let alias = decl(
        "pick",
        DeclKind::Def(
            vec![param("x"), param("y")],
            "A".into(),
            vec![Equation {
                pos: POS,
                lhs: app("pick", vec![name("x"), name("y")]),
                rhs: name("x"),
            }],
        ),
    );
    let base = app("pick", vec![name("a"), name("a")]);
    let nested = app("pick", vec![name("a"), base.clone()]);
    let source = [
        decl("A", DeclKind::Sort),
        predicate("P"),
        alias,
        decl(
            "allP",
            DeclKind::Axiom(vec![param("x")], predicate_on("P", "x")),
        ),
        theorem(
            vec![],
            app("P", vec![nested]),
            vec![Use {
                args: vec![base],
                ..use_with("allP", &[], &[])
            }],
            true,
        ),
    ];
    let case = &close_cases(&source, "target").unwrap()[0];
    assert_eq!(case.steps, ["goal: P(a)", "allP: a"]);
    assert!(case.open.is_none());
    assert!(check(&source, Some("target")).is_ok());
}

mod limits;

mod diagnostics;

mod structured;
