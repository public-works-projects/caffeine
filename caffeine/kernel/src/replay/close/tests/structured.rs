use super::*;
use crate::syntax::{Case, Constructor};
use crate::{CheckFailure, GroundValue, OpenGoal, check_detailed};

fn open_details(source: &[Decl], selected: &str) -> OpenGoal {
    let failure = check_detailed(source, Some(selected)).unwrap_err();
    let legacy = check(source, Some(selected)).unwrap_err();
    assert_eq!(failure.error().pos, legacy.pos);
    assert_eq!(failure.error().message, legacy.message);
    let CheckFailure::Open(goal) = failure else {
        panic!("expected open goal, got {failure:?}");
    };
    goal
}

fn wide_goal(count: usize) -> Vec<Decl> {
    let mut source = vec![decl("A", DeclKind::Sort)];
    let mut target = theorem(vec![], Expr::False, vec![], true);
    let DeclKind::Theorem { requires, .. } = &mut target.kind else {
        unreachable!()
    };
    for i in 0..count {
        let symbol = format!("p{i:02}");
        source.push(decl(&symbol, DeclKind::Function(vec![], "Bool".into())));
        requires.push((format!("h{i:02}"), name(&symbol)));
    }
    source.push(target);
    source
}

#[test]
fn assignment_values_match_the_text_and_report_actual_truncation() {
    for count in [0, 12, 13] {
        let source = wide_goal(count);
        let open = open_details(&source, "target");
        assert_eq!(open.theorem, "target");
        assert_eq!(open.case, None);
        let assignment = open.assignment.unwrap();
        let expected: Vec<_> = (0..count.min(12))
            .map(|i| GroundValue {
                term: format!("p{i:02}"),
                value: true,
            })
            .collect();
        assert_eq!(assignment.values, expected);
        assert!(!assignment.partial_datatypes);
        assert_eq!(assignment.truncated, count == 13);
        assert_eq!(open.error.message.contains('…'), assignment.truncated);
        assert_eq!(
            open.error.message.contains("Ground assignments include"),
            count > 0
        );
        let displayed = &close_cases(&source, "target").unwrap()[0].open;
        assert!(open.error.message.ends_with(displayed.as_deref().unwrap()));
    }
}

#[test]
fn open_prefix_uses_its_own_theorem_name_and_has_no_fabricated_assignment() {
    let mut later = theorem(vec![], Expr::False, vec![], true);
    later.name = "later".into();
    let source = [
        decl("A", DeclKind::Sort),
        theorem(vec![], Expr::False, vec![], false),
        later,
    ];
    let missing = open_details(&source, "later");
    assert_eq!(missing.theorem, "target");
    assert!(missing.assignment.is_none());
    assert!(missing.error.message.ends_with("missing close"));
    let rejected = check_detailed(&source[..1], Some("open goal")).unwrap_err();
    assert!(matches!(rejected, CheckFailure::Rejected(_)));
    assert!(rejected.error().message.contains("open goal"));
    let again = open_details(&source, "later");
    assert_eq!(again.error.message, missing.error.message);
}

#[test]
fn an_exhausted_ground_check_has_no_assignment() {
    let source = [
        decl("A", DeclKind::Sort),
        decl(
            "wide",
            DeclKind::Function(vec!["Bool".into(); 513], "Bool".into()),
        ),
        theorem(vec![], app("wide", vec![Expr::False; 513]), vec![], true),
    ];
    let open = open_details(&source, "target");
    assert!(open.assignment.is_none());
    assert!(
        open.error
            .message
            .ends_with("ground check step or term limit exceeded")
    );
}

fn arm(constructor: &str, fields: &[&str], hypotheses: &[&str], uses: Vec<Use>) -> Case {
    Case {
        pos: POS,
        constructor: constructor.into(),
        fields: fields.iter().map(|s| (*s).into()).collect(),
        hypotheses: hypotheses.iter().map(|s| (*s).into()).collect(),
        proof: Proof {
            pos: POS,
            kind: ProofKind::Close {
                lines: uses
                    .into_iter()
                    .map(crate::syntax::ProofLine::Use)
                    .collect(),
                complete: true,
            },
        },
    }
}

fn inductive_goal(goal: Expr, uses: Vec<Use>) -> Vec<Decl> {
    let mut target = theorem(vec![], goal, vec![], true);
    let DeclKind::Theorem { params, proof, .. } = &mut target.kind else {
        unreachable!()
    };
    *params = vec![Param {
        name: "n".into(),
        sort: "Nat".into(),
    }];
    proof.kind = ProofKind::Induction {
        close: false,
        var: "n".into(),
        cases: vec![
            arm("Zero", &[], &[], vec![]),
            arm("Succ", &["k"], &["ih"], uses),
        ],
    };
    vec![
        decl(
            "Nat",
            DeclKind::Data(vec![
                Constructor {
                    name: "Zero".into(),
                    fields: vec![],
                },
                Constructor {
                    name: "Succ".into(),
                    fields: vec!["Nat".into()],
                },
            ]),
        ),
        target,
    ]
}

#[test]
fn open_induction_arm_exposes_its_name_and_partial_datatype_assignment() {
    let goal = Expr::Eq(Box::new(name("n")), Box::new(name("Zero")));
    let source = inductive_goal(goal, vec![]);
    let cases = close_cases(&source, "target").unwrap();
    assert!(cases[0].open.is_none());
    let open = open_details(&source, "target");
    assert_eq!(open.case.as_deref(), Some("Succ"));
    assert!(
        open.error
            .message
            .contains(cases[1].open.as_deref().unwrap())
    );
    let assignment = open.assignment.unwrap();
    assert!(assignment.partial_datatypes);
    assert!(!assignment.truncated);
    assert!(assignment.values.contains(&GroundValue {
        term: "(Succ(k) = Zero)".into(),
        value: false
    }));
}

#[test]
fn malformed_later_arm_still_takes_precedence_over_the_first_open_arm() {
    let source = inductive_goal(Expr::False, vec![use_with("unknown", &[], &[])]);
    let rejected = check_detailed(&source, Some("target")).unwrap_err();
    assert!(matches!(rejected, CheckFailure::Rejected(_)));
    let legacy = check(&source, Some("target")).unwrap_err();
    let inspect = close_cases(&source, "target").unwrap_err();
    assert_eq!(legacy.pos, rejected.error().pos);
    assert_eq!(legacy.message, rejected.error().message);
    assert_eq!(legacy.message, inspect.message);
    assert!(legacy.message.contains("case Succ: unknown fact 'unknown'"));
}

#[test]
fn covering_a_leaf_is_independent_of_diagnostic_positions() {
    let goal = Expr::Eq(Box::new(name("n")), Box::new(name("n")));
    for shared in [false, true] {
        for local in [[true, true], [false, true], [true, false], [false, false]] {
            let mut source = inductive_goal(goal.clone(), vec![]);
            let DeclKind::Theorem { proof, .. } = &mut source[1].kind else {
                unreachable!()
            };
            let ProofKind::Induction { cases, close, .. } = &mut proof.kind else {
                unreachable!()
            };
            *close = shared;
            for (case, written) in cases.iter_mut().zip(local) {
                let ProofKind::Close { complete, .. } = &mut case.proof.kind else {
                    unreachable!()
                };
                *complete = written;
                // A caller may construct a tree with every location identical.
                case.pos = POS;
                case.proof.pos = POS;
            }
            let expected = local.map(|written| written || shared);
            assert_eq!(check(&source, None).is_ok(), expected.iter().all(|&ok| ok));
            let cases = close_cases(&source, "target").unwrap();
            for (case, closed) in cases.iter().zip(expected) {
                assert_eq!(case.open.is_none(), closed);
            }
        }
    }
}
