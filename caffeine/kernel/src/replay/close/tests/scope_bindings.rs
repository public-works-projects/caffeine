use super::*;
use crate::syntax::{BranchTest, Case, Constructor, GuardArm, ProofLine};
use crate::{ProgramPoint, ProofScope, proof_scope};

fn point(path: &[usize], lines: usize, after_split: bool) -> ProgramPoint<'_> {
    ProgramPoint {
        path,
        lines,
        after_split,
        closed: false,
    }
}

fn expect(scope: &ProofScope, bindings: &[(&str, &str)]) {
    assert_eq!(
        scope.bindings,
        bindings
            .iter()
            .map(|&(name, sort)| (name.into(), sort.into()))
            .collect()
    );
}

#[test]
fn only_a_committed_use_introduces_witness_bindings() {
    let source = guarded(
        vec![
            use_with("h", &[], &["w"]),
            use_with("h", &[], &["partial", "extra"]),
            use_with("h", &[], &["later"]),
        ],
        false,
    );
    let before = proof_scope(&source, "target", point(&[], 0, false)).unwrap();
    expect(&before, &[("a", "A")]);
    let after = proof_scope(&source, "target", point(&[], 1, false)).unwrap();
    expect(&after, &[("a", "A"), ("w", "A")]);
    assert!(after.error.is_none());
    for lines in [2, 3] {
        let after_failure = proof_scope(&source, "target", point(&[], lines, false)).unwrap();
        expect(&after_failure, &[("a", "A"), ("w", "A")]);
        assert!(after_failure.error.unwrap().contains("unexpected witness"));
    }
}

fn guarded_arm(witness: &str) -> GuardArm {
    GuardArm {
        pos: POS,
        proof: Proof {
            pos: POS,
            kind: ProofKind::Close {
                lines: vec![ProofLine::Use(use_with("h", &[], &[witness]))],
                complete: false,
            },
        },
    }
}

fn guarded_split(blocked: bool) -> Vec<Decl> {
    let mut source = guarded(vec![], false);
    let DeclKind::Theorem { proof, .. } = &mut source.last_mut().unwrap().kind else {
        unreachable!();
    };
    let mut prefix = vec![ProofLine::Use(use_with("h", &[], &["common"]))];
    if blocked {
        prefix.push(ProofLine::Use(use_with("h", &[], &["partial", "extra"])));
    }
    proof.kind = ProofKind::Guarded {
        prefix,
        test: BranchTest::If(name("E")),
        arms: vec![guarded_arm("left"), guarded_arm("right")],
        close: true,
    };
    source
}

#[test]
fn guard_children_inherit_common_witnesses_but_do_not_share_arm_witnesses() {
    let source = guarded_split(false);
    let common = [("a", "A"), ("common", "A")];
    for (index, witness) in [(0, "left"), (1, "right")] {
        let before = proof_scope(&source, "target", point(&[index], 0, false)).unwrap();
        expect(&before, &common);
        let after = proof_scope(&source, "target", point(&[index], 1, false)).unwrap();
        expect(&after, &[common[0], common[1], (witness, "A")]);
        assert!(after.error.is_none());
    }
    let join = proof_scope(&source, "target", point(&[], 1, true)).unwrap();
    expect(&join, &common);
    let blocked = guarded_split(true);
    let arm = proof_scope(&blocked, "target", point(&[1], 1, false)).unwrap();
    expect(&arm, &common);
    assert!(arm.error.unwrap().contains("unexpected witness"));
}

fn constructor_case(constructor: &str, fields: &[&str], hypotheses: &[&str]) -> Case {
    Case {
        pos: POS,
        constructor: constructor.into(),
        fields: fields.iter().map(|s| (*s).into()).collect(),
        hypotheses: hypotheses.iter().map(|s| (*s).into()).collect(),
        proof: Proof {
            pos: POS,
            kind: ProofKind::Close {
                lines: vec![],
                complete: false,
            },
        },
    }
}

fn list_induction(field: &str) -> Vec<Decl> {
    let mut list = decl(
        "List",
        DeclKind::Data(vec![
            Constructor {
                name: "Nil".into(),
                fields: vec![],
            },
            Constructor {
                name: "Cons".into(),
                fields: vec!["X".into(), "List[X]".into()],
            },
        ]),
    );
    list.sort_params = vec!["X".into()];
    let mut target = theorem(vec![], imp(Expr::False, Expr::False), vec![], false);
    target.sort_params = vec!["A".into()];
    let DeclKind::Theorem { params, proof, .. } = &mut target.kind else {
        unreachable!();
    };
    *params = vec![
        Param {
            name: "xs".into(),
            sort: "List[A]".into(),
        },
        Param {
            name: "flag".into(),
            sort: "Bool".into(),
        },
    ];
    proof.kind = ProofKind::Induction {
        var: "xs".into(),
        cases: vec![
            constructor_case("Nil", &[], &[]),
            constructor_case("Cons", &["head", field], &["ih"]),
        ],
        close: true,
    };
    vec![list, target]
}

#[test]
fn constructor_locals_have_specialized_source_sorts_and_leave_at_the_join() {
    let source = list_induction("tail");
    let nil = proof_scope(&source, "target", point(&[0], 0, false)).unwrap();
    expect(&nil, &[("flag", "Bool")]);
    let cons = proof_scope(&source, "target", point(&[1], 0, false)).unwrap();
    expect(
        &cons,
        &[("flag", "Bool"), ("head", "A"), ("tail", "List[A]")],
    );
    let parent = [("flag", "Bool"), ("xs", "List[A]")];
    for after_split in [false, true] {
        let outer = proof_scope(&source, "target", point(&[], 0, after_split)).unwrap();
        expect(&outer, &parent);
    }
    let bad_arm = list_induction("flag");
    let unavailable = proof_scope(&bad_arm, "target", point(&[1], 0, false)).unwrap_err();
    assert!(unavailable.message.contains("already in scope"));
    let unaffected = proof_scope(&bad_arm, "target", point(&[0], 0, false)).unwrap();
    expect(&unaffected, &[("flag", "Bool")]);
}

#[test]
fn a_witness_can_reuse_the_name_of_a_substituted_parameter() {
    let mut source = list_induction("tail");
    let witness = Expr::Forall(
        Param {
            name: "b".into(),
            sort: "Bool".into(),
        },
        Box::new(Expr::False),
    );
    source.insert(
        1,
        decl(
            "inhabited",
            DeclKind::Axiom(vec![], imp(witness, Expr::False)),
        ),
    );
    let DeclKind::Theorem { proof, .. } = &mut source[2].kind else {
        unreachable!();
    };
    let ProofKind::Induction { cases, .. } = &mut proof.kind else {
        unreachable!();
    };
    let ProofKind::Close { lines, .. } = &mut cases[0].proof.kind else {
        unreachable!();
    };
    lines.push(ProofLine::Use(use_with("inhabited", &[], &["xs"])));
    let before = proof_scope(&source, "target", point(&[0], 0, false)).unwrap();
    expect(&before, &[("flag", "Bool")]);
    let after = proof_scope(&source, "target", point(&[0], 1, false)).unwrap();
    expect(&after, &[("flag", "Bool"), ("xs", "Bool")]);
    let join = proof_scope(&source, "target", point(&[], 0, true)).unwrap();
    expect(&join, &[("flag", "Bool"), ("xs", "List[A]")]);
}
