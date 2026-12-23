use super::*;
use caffeine_kernel::syntax::{Param, Pos};

mod conventions;

fn local(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn goal(expr: Expr) -> Obligation {
    Obligation {
        theorem: "divide".into(),
        case: None,
        check: None,
        locals: ["n", "d", "e"]
            .into_iter()
            .map(|n| (n.into(), "Int".into()))
            .collect(),
        globals: Default::default(),
        definitions: Default::default(),
        instances: Vec::new(),
        hypotheses: Default::default(),
        goal: expr,
        original: String::new(),
        signatures: Default::default(),
        reserved: Default::default(),
    }
}

fn rem(n: Expr, d: Expr) -> Expr {
    binary("$int.mod", n, d)
}

fn div(n: Expr, d: Expr) -> Expr {
    binary("$int.div", n, d)
}

fn upper(d: Expr) -> Expr {
    binary("$int.lt", rem(local("n"), d.clone()), d)
}

fn different(a: Expr, b: Expr) -> Expr {
    Expr::Imp(Box::new(equal(a, b)), Box::new(Expr::False))
}

fn instance(facts: Vec<Expr>) -> (Pos, String, Vec<Expr>) {
    (Pos::default(), "lemma".into(), facts)
}

#[test]
fn signed_pairs_propose_the_requested_selector_first() {
    for (n, d, q, r) in [
        ("17", "5", "3", "2"),
        ("-17", "5", "-4", "3"),
        ("17", "-5", "-3", "2"),
        ("-17", "-5", "4", "3"),
        ("-15", "-5", "3", "0"),
        ("0", "-5", "0", "0"),
    ] {
        let quotient = div(literal(n), literal(d));
        let remainder = rem(literal(n), literal(d));
        let obligation = goal(equal(remainder.clone(), literal(r)));
        let rows = candidates(&obligation);
        assert_eq!(rows.len(), 5);
        assert_eq!(
            rows[0].working,
            format!("euclid remainder({n}, {d}, {q}, {r})")
        );
        assert_eq!(rows[0].conclusion, equal(remainder, literal(r)));
        assert_eq!(
            rows[1].working,
            format!("euclid quotient({n}, {d}, {q}, {r})")
        );
        assert_eq!(rows[1].conclusion, equal(quotient, literal(q)));
    }
    let obligation = goal(equal(div(literal("-17"), literal("-5")), literal("4")));
    assert_eq!(
        candidates(&obligation)[0].working,
        "euclid quotient(-17, -5, 4, 3)"
    );
}

#[test]
fn target_pairs_precede_visible_pairs_and_repetitions() {
    let left = rem(local("n"), literal("5"));
    let right = div(local("n"), literal("-7"));
    let mut obligation = goal(equal(left.clone(), literal("0")));
    obligation
        .hypotheses
        .insert("first".into(), equal(right, left));
    let rows = candidates(&obligation);
    assert_eq!(rows.len(), 6);
    assert_eq!(rows[0].working, "euclid lower(n, 5)");
    assert_eq!(rows[3].working, "euclid identity(n, -7)");
}

#[test]
fn strict_sign_precedes_disequality_and_sets_the_exact_upper_bound() {
    let mut obligation = goal(upper(local("d")));
    obligation
        .hypotheses
        .insert("different".into(), different(local("d"), literal("0")));
    obligation
        .instances
        .push(instance(vec![Expr::False, Expr::False]));
    let sign = binary("$int.gt", literal("0"), local("d"));
    obligation.instances.push(instance(vec![sign]));
    let rows = candidates(&obligation);
    assert_eq!(rows.len(), 3);
    assert!(
        rows[..2]
            .iter()
            .all(|row| row.working.ends_with(" from @2"))
    );
    assert_eq!(rows[1].working, "euclid upper(n, d) from @2");
    assert_eq!(rows[2].working, "euclid identity(n, d)");
    assert_eq!(
        rows[1].conclusion,
        binary(
            "$int.lt",
            rem(local("n"), local("d")),
            binary("$int.mul", literal("-1"), local("d"))
        )
    );

    obligation.hypotheses.insert(
        "positive".into(),
        binary("$int.lt", literal("0"), local("d")),
    );
    let rows = candidates(&obligation);
    assert_eq!(rows[1].working, "euclid upper(n, d) from positive");
    assert_eq!(rows[1].conclusion, obligation.goal);
}

#[test]
fn exact_named_disequality_licenses_only_the_lower_bound() {
    let mut obligation = goal(upper(local("d")));
    obligation
        .hypotheses
        .insert("nonzero".into(), different(literal("0"), local("d")));
    let rows = candidates(&obligation);
    assert_eq!(
        rows.iter()
            .map(|row| row.working.as_str())
            .collect::<Vec<_>>(),
        ["euclid lower(n, d) from nonzero", "euclid identity(n, d)"]
    );
}

#[test]
fn unaddressable_or_nonmatching_facts_do_not_license_bounds() {
    let c = binary("$int.lt", literal("0"), local("d"));
    let mut obligation = goal(Expr::Imp(Box::new(c.clone()), Box::new(upper(local("d")))));
    obligation.hypotheses.insert("$guard".into(), c.clone());
    obligation.hypotheses.insert(
        "nested".into(),
        Expr::Or(Box::new(c.clone()), Box::new(Expr::False)),
    );
    obligation
        .hypotheses
        .insert("wrongDivisor".into(), different(local("e"), literal("0")));
    obligation
        .hypotheses
        .insert("weak".into(), binary("$int.le", literal("0"), local("d")));
    obligation.globals.insert("global".into(), c.clone());
    obligation.instances.push(instance(vec![c, Expr::False]));
    let rows = candidates(&obligation);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].working, "euclid identity(n, d)");
}

#[test]
fn guards_and_pairs_ignore_bound_terms() {
    let bind = |body| {
        Expr::Forall(
            Param {
                name: "n".into(),
                sort: "Int".into(),
            },
            Box::new(body),
        )
    };
    let mut obligation = goal(bind(upper(literal("5"))));
    assert!(candidates(&obligation).is_empty());

    obligation.goal = upper(local("d"));
    obligation
        .instances
        .push(instance(vec![bind(different(local("d"), literal("0")))]));
    let rows = candidates(&obligation);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].working, "euclid identity(n, d)");
}

#[test]
fn impossible_and_excessive_operands_are_skipped() {
    for divisor in [
        literal("-0"),
        literal("05"),
        literal(&"9".repeat(117)),
        local("unknown"),
        local("bool"),
        Expr::App("$int.add".into(), vec![literal("1"); 200]),
    ] {
        let mut obligation = goal(upper(divisor));
        obligation.locals.insert("bool".into(), "Bool".into());
        assert!(candidates(&obligation).is_empty());
    }
    let mut wide = local("n");
    for _ in 0..8 {
        wide = binary("$int.add", wide.clone(), wide);
    }
    assert!(candidates(&goal(equal(rem(wide, literal("5")), literal("0")))).is_empty());
}

#[test]
fn pair_cap_preserves_the_earliest_eight_pairs() {
    let obligation = goal(Expr::App(
        "all".into(),
        (1..=12)
            .map(|d| equal(div(literal("-17"), literal(&d.to_string())), literal("0")))
            .collect(),
    ));
    let rows = candidates(&obligation);
    assert_eq!(rows.len(), 40);
    assert_eq!(rows[0].working, "euclid quotient(-17, 1, -17, 0)");
    assert_eq!(rows[35].working, "euclid quotient(-17, 8, -3, 7)");
}

#[test]
fn emitted_literal_rows_replay_from_source() {
    let spec = "spec claim(n: Int) { remEuclid(n, -5) = divEuclid(n, 5) }";
    let open = format!("{spec}\nproof claim {{ close }}");
    let document = crate::parser::parse(&open).unwrap();
    let cases = caffeine_kernel::close_cases(&document.decls, "claim").unwrap();
    let goal = &cases[0].goal;
    let candidates = candidates(goal);
    assert_eq!(candidates.len(), 6);
    for candidate in candidates {
        let claim = rendered(goal, &candidate.conclusion).unwrap();
        let working = candidate.working;
        let source = format!(
            "spec checked(n: Int) {{ {claim} }}\nproof checked {{ arith evidence: {claim} by {working}\nclose }}"
        );
        let parsed =
            crate::parser::parse(&source).unwrap_or_else(|error| panic!("{source}\n{error:?}"));
        caffeine_kernel::check(&parsed.decls, Some("checked"))
            .unwrap_or_else(|error| panic!("{source}\n{error:?}"));
    }
}
