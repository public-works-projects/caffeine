//! Direct inputs bypass all parsing and dependency elaboration.
use super::*;
use crate::{ProgramPoint, proof_scope, termination_rows};

fn scheme(mut d: Decl, params: &[&str]) -> Decl {
    d.sort_params = params.iter().map(|p| (*p).into()).collect();
    d
}

fn truth() -> Expr {
    imp(Expr::False, Expr::False)
}

fn reject_all_inputs(decls: &[Decl]) {
    assert!(check(decls, Some("target")).is_err());
    assert!(close_cases(decls, "target").is_err());
    assert!(termination_rows(decls, "target").is_err());
    let point = ProgramPoint {
        path: &[],
        lines: 0,
        after_split: false,
        closed: false,
    };
    assert!(proof_scope(decls, "target", point).is_err());
}

#[test]
fn malformed_binders_are_rejected_before_any_observation() {
    for params in [
        vec!["A", "A"],
        vec!["Bool"],
        vec!["Int"],
        vec!["target"],
        vec!["old"],
        vec!["A[X]"],
        vec![""],
        vec!["$int.0"],
    ] {
        let d = scheme(theorem(vec![], truth(), vec![], true), &params);
        reject_all_inputs(&[decl("old", DeclKind::Sort), d]);
    }
    let target = scheme(theorem(vec![], truth(), vec![], true), &["A"]);
    let mut fake = decl("h[A]", DeclKind::Axiom(vec![], Expr::False));
    reject_all_inputs(&[fake.clone(), target.clone()]);
    fake.name = "A".into();
    reject_all_inputs(&[fake, target]);
}

#[test]
fn an_admitted_scheme_cannot_extend_the_callers_sort_scope() {
    let mut first = scheme(theorem(vec![], truth(), vec![], true), &["A"]);
    first.name = "first".into();
    let target = theorem(vec![], truth(), vec![], true);
    reject_all_inputs(&[first.clone(), target.clone()]);
    let source = [first, decl("A", DeclKind::Sort), target];
    assert_eq!(check(&source, None).unwrap().len(), 2);
}

#[test]
fn phantom_spec_formals_still_require_a_complete_and_well_sorted_tuple() {
    let axiom = scheme(decl("bottom", DeclKind::Axiom(vec![], Expr::False)), &["X"]);
    for (key, valid) in [
        ("bottom[A]", true),
        ("bottom[Bool]", true),
        ("bottom", false),
        ("bottom[]", false),
        ("bottom[A,A]", false),
        ("bottom[X]", false),
        ("bottom[A]junk", false),
        ("bottom[ A]", false),
        ("bottom[A[A]]", false),
    ] {
        let proof = theorem(vec![], Expr::False, vec![use_with(key, &[], &[])], true);
        let source = [decl("A", DeclKind::Sort), axiom.clone(), proof];
        let result = check(&source, None);
        assert_eq!(result.is_ok(), valid, "{key}: {result:?}");
        if let Ok(reports) = result {
            assert_eq!(reports[0].axioms, ["bottom"]);
            assert!(reports[0].dependencies[0].contains("[X]"));
        }
    }
}

#[test]
fn cycle_across_two_applications_cannot_become_two_independent_proofs() {
    let member = |name: &str, call: &str| {
        let mut d = theorem(vec![], Expr::False, vec![use_with(call, &["a"], &[])], true);
        d.name = name.into();
        scheme(d, &["A"])
    };
    for peer in ["peer[A]", "peer[Bool]"] {
        let source = [member("target", peer), member("peer", "target[A]")];
        let error = check(&source, Some("target")).unwrap_err();
        assert!(error.message.contains("Proof cycle"), "{error:?}");
    }
}

#[test]
fn distinct_formals_cannot_grant_two_distinct_boolean_values() {
    // Under A = B the two actual values are identical. Neither result
    // equality nor result disequality is licensed at arbitrary rigid sorts.
    let seed = scheme(decl("seed", DeclKind::Function(vec![], "X".into())), &["X"]);
    let pred = scheme(
        decl("p", DeclKind::Function(vec!["X".into()], "Bool".into())),
        &["X"],
    );
    let left = predicate_on("p[A]", "seed[A]");
    let right = predicate_on("p[B]", "seed[B]");
    let eq = Expr::Eq(Box::new(left), Box::new(right));
    for goal in [eq.clone(), imp(eq, Expr::False)] {
        let target = scheme(theorem(vec![], goal, vec![], true), &["A", "B"]);
        let source = [seed.clone(), pred.clone(), target];
        let ob = &close_cases(&source, "target").unwrap()[0].goal;
        assert_eq!(ob.signatures["p[B]"].0, ["B"]);
        assert!(check(&source, None).is_err());
    }
}
