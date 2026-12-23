use crate::syntax::{
    Case, Constructor, Decl, DeclKind, Expr, Measure, Param, Pos, Proof, ProofKind, Use,
};
use crate::termination::Relation::{Same, Smaller};
use crate::{check, close_cases, termination_rows};

const POS: Pos = Pos { line: 1, column: 1 };

fn decl(name: &str, kind: DeclKind) -> Decl {
    Decl {
        sort_params: Vec::new(),
        name: name.into(),
        kind,
        pos: POS,
    }
}

fn ctor(name: &str, fields: &[&str]) -> Constructor {
    Constructor {
        name: name.into(),
        fields: fields.iter().map(|s| (*s).into()).collect(),
    }
}

fn param(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn app(name: &str, args: Vec<Expr>) -> Expr {
    Expr::App(name.into(), args)
}

fn n(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn implies(a: Expr, b: Expr) -> Expr {
    Expr::Imp(Box::new(a), Box::new(b))
}

fn use_(name: &str, args: Vec<Expr>) -> Use {
    Use {
        name: name.into(),
        args,
        witnesses: vec![],
        pos: POS,
    }
}

fn proof(kind: ProofKind) -> Proof {
    Proof { kind, pos: POS }
}

fn close(uses: Vec<Use>) -> Proof {
    proof(ProofKind::Close {
        lines: uses
            .into_iter()
            .map(crate::syntax::ProofLine::Use)
            .collect(),
        complete: true,
    })
}

fn case(ctor: &str, fields: &[&str], uses: Vec<Use>) -> Case {
    Case {
        constructor: ctor.into(),
        fields: fields.iter().map(|s| (*s).into()).collect(),
        hypotheses: vec![],
        pos: POS,
        proof: close(uses),
    }
}

fn measured(index: usize, rank: u32, body: Proof) -> Proof {
    let measure = Measure {
        rank,
        ..Measure::single(index)
    };
    proof(ProofKind::Measured {
        measure,
        proof: Box::new(body),
    })
}

fn theorem(name: &str, params: Vec<Param>, goal: Expr, proof: Proof) -> Decl {
    decl(
        name,
        DeclKind::Theorem {
            params,
            requires: vec![],
            goal,
            proof,
        },
    )
}

fn peano() -> Decl {
    decl(
        "Nat",
        DeclKind::Data(vec![ctor("Z", &[]), ctor("S", &["Nat"])]),
    )
}

fn predicate(name: &str, sort: &str) -> Decl {
    decl(name, DeclKind::Function(vec![sort.into()], "Bool".into()))
}

fn phase_pair(base: Expr, rank: u32, child: Expr) -> Vec<Decl> {
    let a = proof(ProofKind::Match {
        close: false,
        var: "a".into(),
        cases: vec![
            case("Z", &[], vec![use_("base", vec![])]),
            case(
                "S",
                &["k"],
                vec![use_("right", vec![child]), use_("step", vec![n("k")])],
            ),
        ],
    });
    let b = close(vec![use_("left", vec![n("b")])]);
    vec![
        peano(),
        predicate("P", "Nat"),
        decl("base", DeclKind::Axiom(vec![], base)),
        decl(
            "step",
            DeclKind::Axiom(
                vec![param("x", "Nat")],
                implies(
                    app("P", vec![n("x")]),
                    app("P", vec![app("S", vec![n("x")])]),
                ),
            ),
        ),
        theorem(
            "left",
            vec![param("a", "Nat")],
            app("P", vec![n("a")]),
            measured(0, 0, a),
        ),
        theorem(
            "right",
            vec![param("b", "Nat")],
            app("P", vec![n("b")]),
            measured(0, rank, b),
        ),
    ]
}

#[test]
fn a_component_checks_structural_and_phase_descent_and_keeps_external_dependencies() {
    let source = phase_pair(app("P", vec![n("Z")]), 1, n("k"));
    let reports = check(&source, None).unwrap();
    assert_eq!(reports.len(), 2);
    for report in &reports {
        assert_eq!(report.axioms, ["base", "step"]);
    }
    let rows = termination_rows(&source, "right").unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!((&*rows[0].caller, &*rows[0].callee), ("left", "right"));
    assert_eq!(rows[0].case.as_deref(), Some("S"));
    assert_eq!(rows[0].relations, [vec![Smaller]]);
    assert_eq!(rows[1].relations, [vec![Same]]);
    let cases = close_cases(&source, "right").unwrap();
    assert!(cases[0].open.is_none());
    assert!(!cases[0].goal.globals.contains_key("left"));
    assert!(!cases[0].goal.globals.contains_key("right"));
    assert_eq!(cases[0].goal.instances[0].1, "left");
}

#[test]
fn a_failing_sibling_prevents_selected_success_and_marks_locally_closed_cases_open() {
    let source = phase_pair(implies(Expr::False, Expr::False), 1, n("k"));
    assert!(
        check(&source, Some("left"))
            .unwrap_err()
            .message
            .contains("case Z")
    );
    assert!(
        check(&source, Some("right"))
            .unwrap_err()
            .message
            .contains("case Z")
    );
    let cases = close_cases(&source, "right").unwrap();
    assert!(cases[0].open.as_ref().unwrap().contains("case Z"));
}

#[test]
fn same_rank_or_reconstructed_parent_calls_fail_even_if_rows_are_available() {
    for source in [
        phase_pair(app("P", vec![n("Z")]), 0, n("k")),
        phase_pair(app("P", vec![n("Z")]), 1, app("S", vec![n("k")])),
    ] {
        assert!(
            check(&source, Some("right"))
                .unwrap_err()
                .message
                .contains("does not decrease")
        );
        assert_eq!(termination_rows(&source, "left").unwrap().len(), 2);
    }
}

#[test]
fn a_recursive_application_keeps_all_its_premises() {
    let mut source = phase_pair(app("P", vec![n("Z")]), 1, n("k"));
    source.insert(2, predicate("Guard", "Nat"));
    let DeclKind::Theorem { requires, .. } = &mut source[6].kind else {
        unreachable!()
    };
    requires.push(("condition".into(), app("Guard", vec![n("b")])));
    let failure = check(&source, Some("left")).unwrap_err();
    assert!(failure.message.contains("case S: open goal"), "{failure:?}");
}

#[test]
fn mutual_datatype_fields_can_decrease_across_sorts() {
    let tree = decl(
        "Tree",
        DeclKind::Data(vec![ctor("Leaf", &[]), ctor("Node", &["Forest"])]),
    );
    let forest = decl(
        "Forest",
        DeclKind::Data(vec![ctor("Nil", &[]), ctor("Cons", &["Tree", "Forest"])]),
    );
    let trees = proof(ProofKind::Match {
        close: false,
        var: "t".into(),
        cases: vec![
            case("Leaf", &[], vec![]),
            case("Node", &["xs"], vec![use_("forests", vec![n("xs")])]),
        ],
    });
    let forests = proof(ProofKind::Match {
        close: false,
        var: "f".into(),
        cases: vec![
            case("Nil", &[], vec![]),
            case("Cons", &["x", "xs"], vec![use_("trees", vec![n("x")])]),
        ],
    });
    let truth = implies(Expr::False, Expr::False);
    let source = [
        tree,
        forest,
        theorem(
            "trees",
            vec![param("t", "Tree")],
            truth.clone(),
            measured(0, 0, trees),
        ),
        theorem(
            "forests",
            vec![param("f", "Forest")],
            truth,
            measured(0, 0, forests),
        ),
    ];
    assert_eq!(check(&source, None).unwrap().len(), 2);
    assert!(
        termination_rows(&source, "trees")
            .unwrap()
            .iter()
            .all(|row| row.relations == [vec![Smaller]])
    );
}

#[test]
fn implicit_hypotheses_in_a_recursive_component_also_need_descent() {
    let truth = implies(Expr::False, Expr::False);
    let mut successor = case("S", &["k"], vec![use_("both", vec![n("k"), n("other")])]);
    successor.hypotheses.push("ih".into());
    let body = proof(ProofKind::Induction {
        close: false,
        var: "value".into(),
        cases: vec![case("Z", &[], vec![]), successor],
    });
    let params = vec![param("value", "Nat"), param("other", "Nat")];
    let mut source = [
        peano(),
        theorem(
            "both",
            params.clone(),
            truth.clone(),
            measured(1, 0, body.clone()),
        ),
    ];
    let error = check(&source, None).unwrap_err();
    assert!(error.message.contains("induction hypothesis"), "{error:?}");
    let rows = termination_rows(&source, "both").unwrap();
    assert!(rows[0].implicit);
    assert!(!rows[1].implicit);
    source[1] = theorem("both", params, truth, body);
    assert_eq!(check(&source, None).unwrap().len(), 1);
}

#[test]
fn a_measure_applies_to_implicit_induction_without_explicit_recursive_calls() {
    let mut successor = case("S", &["k"], vec![]);
    successor.hypotheses.push("ih".into());
    let induction = proof(ProofKind::Induction {
        close: false,
        var: "value".into(),
        cases: vec![case("Z", &[], vec![]), successor],
    });
    let statement = |body| {
        theorem(
            "both",
            vec![param("value", "Nat"), param("other", "Nat")],
            implies(Expr::False, Expr::False),
            body,
        )
    };
    let mut source = [peano(), statement(measured(1, 0, induction.clone()))];
    let failure = check(&source, None).unwrap_err();
    assert!(
        failure.message.contains("induction hypothesis"),
        "{failure:?}"
    );
    assert!(close_cases(&source, "both").is_err());
    let rows = termination_rows(&source, "both").unwrap();
    assert_eq!(rows.len(), 1);
    assert!(rows[0].implicit);
    assert_eq!(rows[0].relations[0][0], Smaller);
    for body in [measured(0, 0, induction.clone()), induction] {
        source[1] = statement(body);
        assert_eq!(check(&source, None).unwrap().len(), 1);
    }
}

#[test]
fn advisory_extraction_reports_budget_exhaustion_instead_of_returning_partial_rows() {
    let mut call = use_("many", vec![n("k")]);
    call.pos = Pos {
        line: 12,
        column: 4,
    };
    let body = proof(ProofKind::Match {
        close: false,
        var: "value".into(),
        cases: vec![
            case("Z", &[], vec![]),
            case("S", &["k"], vec![call.clone(); 55_000]),
        ],
    });
    let source = [
        peano(),
        theorem(
            "many",
            vec![param("value", "Nat")],
            implies(Expr::False, Expr::False),
            measured(0, 0, body),
        ),
    ];
    let failure = termination_rows(&source, "many").unwrap_err();
    assert_eq!(failure.pos, call.pos);
    assert!(
        failure
            .message
            .contains("termination row extraction exceeded"),
        "{failure:?}"
    );
    let failure = check(&source, None).unwrap_err();
    assert!(failure.message.contains("open goal"), "{failure:?}");
}

#[test]
fn forward_acyclic_dependencies_preserve_selected_checking() {
    let truth = implies(Expr::False, Expr::False);
    let source = [
        theorem(
            "first",
            vec![],
            truth.clone(),
            close(vec![use_("later", vec![])]),
        ),
        theorem("later", vec![], truth, close(vec![])),
        theorem("open", vec![], Expr::False, close(vec![])),
    ];
    let report = check(&source, Some("first")).unwrap().remove(0);
    assert_eq!(report.direct, ["later"]);
    assert!(check(&source, None).is_err());
}

mod numeric;
