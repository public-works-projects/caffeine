use super::*;
use crate::syntax::{BranchTest, Constructor, GuardArm, Measure, ProofLine};
use crate::{FactOrigin, ProgramPoint, proof_scope, termination_rows};

fn typed(name: &str, sort: &str) -> Param {
    Param {
        name: name.into(),
        sort: sort.into(),
    }
}

fn constructor(name: &str, fields: &[&str]) -> Constructor {
    Constructor {
        name: name.into(),
        fields: fields.iter().map(|s| (*s).into()).collect(),
    }
}

fn pattern(name: &str, fields: &[&str]) -> (String, Vec<String>) {
    (name.into(), fields.iter().map(|s| (*s).into()).collect())
}

fn arm(line: usize, uses: Vec<Use>) -> GuardArm {
    let pos = Pos { line, column: 3 };
    GuardArm {
        pos,
        proof: Proof {
            pos,
            kind: ProofKind::Close {
                complete: false,
                lines: uses.into_iter().map(ProofLine::Use).collect(),
            },
        },
    }
}

fn point(path: &[usize], lines: usize, after_split: bool) -> ProgramPoint<'_> {
    ProgramPoint {
        path,
        lines,
        after_split,
        closed: false,
    }
}

fn proof(source: &mut [Decl]) -> &mut Proof {
    let DeclKind::Theorem { proof, .. } = &mut source.last_mut().unwrap().kind else {
        unreachable!();
    };
    proof
}

fn fixture() -> Vec<Decl> {
    let a = decl("A", DeclKind::Sort);
    let mut list = decl(
        "List",
        DeclKind::Data(vec![
            constructor("Empty", &[]),
            constructor("Cell", &["X", "List[X]"]),
        ]),
    );
    list.sort_params = vec!["X".into()];
    let make = decl(
        "make",
        DeclKind::Function(vec!["A".into()], "List[A]".into()),
    );
    let good = decl(
        "Good",
        DeclKind::Function(vec!["List[A]".into()], "Bool".into()),
    );
    let cell = decl(
        "cellGood",
        DeclKind::Axiom(
            vec![typed("x", "A"), typed("xs", "List[A]")],
            app("Good", vec![app("Cell[A]", vec![name("x"), name("xs")])]),
        ),
    );
    let empty = decl(
        "emptyGood",
        DeclKind::Axiom(vec![], app("Good", vec![name("Empty[A]")])),
    );
    let value = app("make", vec![name("a")]);
    let mut target = theorem(vec![], app("Good", vec![value.clone()]), vec![], false);
    proof(std::slice::from_mut(&mut target)).kind = ProofKind::Guarded {
        prefix: vec![],
        test: BranchTest::Match {
            value: Box::new(value),
            patterns: vec![pattern("Cell", &["head", "tail"]), pattern("Empty", &[])],
        },
        arms: vec![
            arm(2, vec![use_with("cellGood", &["head", "tail"], &[])]),
            arm(3, vec![use_with("emptyGood", &[], &[])]),
        ],
        close: true,
    };
    vec![a, list, make, good, cell, empty, target]
}

#[test]
fn applied_expression_arms_share_exact_guards_with_replay_export_and_cursor() {
    let source = fixture();
    let report = check(&source, Some("target")).unwrap().remove(0);
    assert_eq!(report.direct, ["cellGood", "emptyGood"]);
    let cases = close_cases(&source, "target").unwrap();
    assert!(cases.iter().all(|case| case.open.is_none()));
    let cell = &cases[0].goal;
    let empty = &cases[1].goal;
    assert_eq!(cell.case.as_deref(), Some("Cell"));
    let expected = Expr::Eq(
        Box::new(app("make", vec![name("a")])),
        Box::new(app("Cell[A]", vec![name("head"), name("tail")])),
    );
    assert_eq!(cell.hypotheses["$guard.0"], expected);
    assert_eq!(cell.hypotheses.len(), 1);
    assert_eq!(cell.locals["head"], "A");
    assert_eq!(cell.locals["tail"], "List[A]");
    assert_eq!(cell.signatures["Cell[A]"].0, ["A", "List[A]"]);
    assert_eq!(cell.goal, empty.goal);
    assert!(!empty.locals.contains_key("tail"));
    let cursor = proof_scope(&source, "target", point(&[0], 0, false)).unwrap();
    assert_eq!(cursor.bindings, cell.locals);
    assert_eq!(cursor.path, ["Cell"]);
    assert!(matches!(cursor.facts[0].origin, FactOrigin::Guard(0)));
    assert!(
        cursor.facts[0]
            .text
            .contains("make(a) = Cell[A](head, tail)")
    );
    let join = proof_scope(&source, "target", point(&[], 0, true)).unwrap();
    assert_eq!(join.bindings, empty.locals);
    assert!(join.facts.is_empty());
}

fn rejected(source: &[Decl], text: &str) {
    let error = check(source, Some("target")).unwrap_err();
    assert!(error.message.contains(text), "{error:?}");
    let inspected = close_cases(source, "target").unwrap_err();
    assert_eq!(inspected.pos, error.pos);
    assert_eq!(inspected.message, error.message);
}

#[test]
fn match_validation_rejects_malformed_coverage_ranks_and_fields() {
    for (name, fields, text) in [
        ("Cell[Bool]", &["head", "tail"][..], "not a constructor"),
        ("Cell", &["head"][..], "expected 2 fields"),
        ("Cell", &["head", "head"][..], "duplicate case field"),
        ("Cell", &["a", "tail"][..], "already in scope"),
        ("Cell", &["$guard.0", "tail"][..], "invalid case field"),
    ] {
        let mut source = fixture();
        let ProofKind::Guarded {
            test: BranchTest::Match { patterns, .. },
            ..
        } = &mut proof(&mut source).kind
        else {
            unreachable!();
        };
        patterns[0] = pattern(name, fields);
        rejected(&source, text);
    }
    let mut source = fixture();
    let ProofKind::Guarded {
        test: BranchTest::Match { patterns, .. },
        ..
    } = &mut proof(&mut source).kind
    else {
        unreachable!();
    };
    patterns[1] = pattern("Cell", &[]);
    rejected(&source, "duplicate case");
    let ProofKind::Guarded {
        test: BranchTest::Match { patterns, .. },
        ..
    } = &mut proof(&mut source).kind
    else {
        unreachable!();
    };
    patterns.pop();
    rejected(&source, "one proof arm");
    let ProofKind::Guarded { arms, .. } = &mut proof(&mut source).kind else {
        unreachable!()
    };
    arms.pop();
    rejected(&source, "missing case 'Empty'");
}

#[test]
fn fields_cannot_be_used_in_a_sibling_and_nondatatypes_cannot_split() {
    let mut source = fixture();
    let ProofKind::Guarded { arms, .. } = &mut proof(&mut source).kind else {
        unreachable!()
    };
    arms[1] = arm(3, vec![use_with("cellGood", &["head", "tail"], &[])]);
    rejected(&source, "unknown term");
    let mut source = fixture();
    let ProofKind::Guarded {
        test: BranchTest::Match { value, .. },
        ..
    } = &mut proof(&mut source).kind
    else {
        unreachable!();
    };
    **value = name("a");
    rejected(&source, "requires a finite-tree datatype");
}

#[test]
fn a_prefix_witness_can_be_matched_only_after_its_use_commits() {
    let mut source = fixture();
    let witness = Expr::Forall(typed("x", "List[A]"), Box::new(Expr::False));
    source.insert(
        source.len() - 1,
        decl(
            "inhabited",
            DeclKind::Axiom(vec![], imp(witness, Expr::False)),
        ),
    );
    let ProofKind::Guarded {
        test: BranchTest::Match { value, .. },
        ..
    } = &mut proof(&mut source).kind
    else {
        unreachable!();
    };
    **value = name("w");
    rejected(&source, "unknown term");
    let ProofKind::Guarded { prefix, .. } = &mut proof(&mut source).kind else {
        unreachable!()
    };
    prefix.push(ProofLine::Use(use_with("inhabited", &[], &["w"])));
    let scoped = proof_scope(&source, "target", point(&[0], 0, false)).unwrap();
    assert_eq!(scoped.bindings["w"], "List[A]");
    assert_eq!(scoped.bindings["head"], "A");
    assert!(scoped.error.is_none());
    let ProofKind::Guarded { prefix, .. } = &mut proof(&mut source).kind else {
        unreachable!()
    };
    prefix.insert(
        0,
        ProofLine::Use(use_with("inhabited", &[], &["partial", "extra"])),
    );
    let scoped = proof_scope(&source, "target", point(&[0], 0, false)).unwrap();
    assert_eq!(
        scoped
            .bindings
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["a"]
    );
    assert!(scoped.error.unwrap().contains("unexpected witness"));
}

#[test]
fn expression_match_cannot_license_structural_recursion() {
    let mut source = fixture();
    let DeclKind::Theorem {
        params,
        goal,
        proof: target,
        ..
    } = &mut source.last_mut().unwrap().kind
    else {
        unreachable!();
    };
    *params = vec![typed("xs", "List[A]")];
    *goal = imp(Expr::False, Expr::False);
    let test = BranchTest::Match {
        value: Box::new(name("xs")),
        patterns: vec![pattern("Cell", &["head", "tail"]), pattern("Empty", &[])],
    };
    target.kind = ProofKind::Measured {
        measure: Measure::single(0),
        proof: Box::new(Proof {
            pos: POS,
            kind: ProofKind::Guarded {
                prefix: vec![],
                test,
                arms: vec![
                    arm(2, vec![use_with("target", &["tail"], &[])]),
                    arm(3, vec![]),
                ],
                close: true,
            },
        }),
    };
    let issue = check(&source, Some("target")).unwrap_err();
    assert!(issue.message.contains("decrease"), "{issue:?}");
    let rows = termination_rows(&source, "target").unwrap();
    assert_eq!(rows[0].case.as_deref(), Some("Cell"));
    assert_eq!(
        rows[0].relations,
        [vec![crate::termination::Relation::Unknown]]
    );
}

#[test]
fn match_checks_coverage_without_reordering_arm_diagnostics() {
    let mut source = fixture();
    let ProofKind::Guarded {
        test: BranchTest::Match { patterns, .. },
        arms,
        ..
    } = &mut proof(&mut source).kind
    else {
        unreachable!();
    };
    // A repeated constructor stays an error even if all original slots occur.
    patterns.push(pattern("Cell", &["head", "tail"]));
    arms.push(arm(4, vec![use_with("cellGood", &["head", "tail"], &[])]));
    rejected(&source, "duplicate case 'Cell'");
    assert_eq!(check(&source, Some("target")).unwrap_err().pos.line, 4);

    let ProofKind::Guarded {
        test: BranchTest::Match { patterns, .. },
        ..
    } = &mut proof(&mut source).kind
    else {
        unreachable!();
    };
    patterns[0] = pattern("Cell", &["head"]);
    rejected(&source, "expected 2 fields");
    assert_eq!(check(&source, Some("target")).unwrap_err().pos.line, 2);

    let ProofKind::Guarded {
        test: BranchTest::Match { patterns, .. },
        arms,
        ..
    } = &mut proof(&mut source).kind
    else {
        unreachable!();
    };
    patterns.clear();
    arms.clear();
    // Declaration order is Empty, Cell, but missing diagnostics are alphabetical.
    rejected(&source, "missing case 'Cell'");
}
