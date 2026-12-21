use super::*;

fn negate(term: Expr) -> Expr {
    imp(term, Expr::False)
}

fn conjunction(left: Expr, right: Expr) -> Expr {
    negate(Expr::Or(Box::new(negate(left)), Box::new(negate(right))))
}

#[test]
fn mixed_premise_reports_the_skipped_source_and_a_ground_conjunct() {
    let p = predicate_on("P", "a");
    let q = all("x", predicate_on("Q", "x"));
    let mut source = [
        decl("A", DeclKind::Sort),
        predicate("P"),
        predicate("Q"),
        theorem(
            vec![("h", conjunction(p.clone(), q.clone()))],
            p.clone(),
            vec![],
            true,
        ),
    ];
    let inspect = &close_cases(&source, "target").unwrap()[0];
    let open = inspect.open.as_deref().unwrap();
    assert!(open.contains("The ground facts still allow the goal to be false."));
    assert!(open.contains("P(a) is false"));
    assert!(open.contains("The ground check skips h because it contains a quantifier."));
    assert!(open.contains(
        "Split the conjunction into separate premise lines, keeping P(a) and the other conjuncts."
    ));
    assert_eq!(inspect.omitted.len(), 1);
    assert!(inspect.omitted[0].starts_with("h:"));
    assert!(check(&source, None).unwrap_err().message.contains(open));

    source[3] = theorem(vec![("seen", p.clone()), ("allQ", q)], p, vec![], true);
    let inspect = &close_cases(&source, "target").unwrap()[0];
    assert!(inspect.open.is_none());
    assert!(inspect.omitted[0].starts_with("allQ:"));
    assert!(check(&source, None).is_ok());
}

#[test]
fn quantified_goal_has_its_own_reason_and_points_to_close() {
    let quantifier = all("x", predicate_on("P", "x"));
    let mut t = theorem(
        vec![("h", quantifier.clone())],
        quantifier,
        vec![use_with("h", &["a"], &[])],
        true,
    );
    let DeclKind::Theorem { proof, .. } = &mut t.kind else {
        unreachable!()
    };
    let close = Pos { line: 8, column: 5 };
    proof.pos = close;
    let source = [decl("A", DeclKind::Sort), predicate("P"), t];
    let inspect = &close_cases(&source, "target").unwrap()[0];
    let open = inspect.open.as_deref().unwrap();
    assert!(open.contains("The goal contains a quantifier after unfolding"));
    assert!(open.contains("introduce its binder as a theorem parameter"));
    assert!(!open.contains("Ground assignments"));
    assert!(inspect.effects[0].contains("Ground fact P(a)"));
    let error = check(&source, None).unwrap_err();
    assert_eq!(error.pos, close);
    assert!(error.message.contains(open));
}

#[test]
fn witnessed_effects_record_all_ground_facts_and_stay_with_the_proof_body() {
    let h = use_with("h", &[], &["w"]);
    let law = use_with("law", &["w"], &[]);
    let source = guarded(vec![h, law], true);
    let inspect = &close_cases(&source, "target").unwrap()[0];
    assert!(inspect.open.is_none());
    assert_eq!(inspect.effects.len(), 2);
    let first = &inspect.effects[0];
    assert!(first.starts_with("use h with w\n"));
    assert!(first.contains("Fresh constant w: A (in scope after this line in this proof body)"));
    assert!(first.contains("Ground fact (E or P(w))"));
    assert!(first.contains("Ground fact (E or (Q(w) implies false))"));
    assert_eq!(
        inspect.effects[1],
        "use law(w)\n  Ground fact (P(w) implies Q(w))"
    );
    assert_eq!(inspect.omitted.len(), 1);
    assert!(!inspect.goal.locals.contains_key("w"));
    assert!(!check(&source, None).unwrap()[0].statement.contains("w"));
    let again = &close_cases(&source, "target").unwrap()[0];
    assert_eq!(inspect.effects, again.effects);
    assert_eq!(inspect.omitted, again.omitted);
}
