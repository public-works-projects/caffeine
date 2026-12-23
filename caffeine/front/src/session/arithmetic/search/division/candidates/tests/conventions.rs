use super::*;
use crate::session::arithmetic::{search::division, source::source_rows};

fn application(convention: Convention, quotient: bool, n: Expr, d: Expr) -> Expr {
    let rank = if quotient {
        convention.quotient()
    } else {
        convention.remainder()
    };
    binary(rank, n, d)
}

#[test]
fn signed_witnesses_match_each_convention_in_every_quadrant() {
    for (n, d, trunc, floor) in [
        ("17", "5", ("3", "2"), ("3", "2")),
        ("17", "-5", ("-3", "2"), ("-4", "-3")),
        ("-17", "5", ("-3", "-2"), ("-4", "3")),
        ("-17", "-5", ("3", "-2"), ("3", "-2")),
        ("-3", "5", ("0", "-3"), ("-1", "2")),
        ("3", "-5", ("0", "3"), ("-1", "-2")),
        ("-3", "-5", ("0", "-3"), ("0", "-3")),
        ("-15", "-5", ("3", "0"), ("3", "0")),
        ("0", "-5", ("0", "0"), ("0", "0")),
        ("-17", "1", ("-17", "0"), ("-17", "0")),
        ("-17", "-1", ("17", "0"), ("17", "0")),
    ] {
        for (convention, rule, (q, r), count) in [
            (Convention::Trunc, "trunc", trunc, 3),
            (Convention::Floor, "floor", floor, 5),
        ] {
            assert_value(n, d, convention, rule, q, r, count);
        }
    }
}

fn assert_value(
    n: &str,
    d: &str,
    convention: Convention,
    rule: &str,
    q: &str,
    r: &str,
    count: usize,
) {
    let quotient = application(convention, true, literal(n), literal(d));
    let remainder = application(convention, false, literal(n), literal(d));
    let q_goal = equal(quotient, literal(q));
    let r_goal = equal(remainder, literal(r));
    let rows = candidates(&goal(r_goal.clone()));
    assert_eq!(rows.len(), count);
    assert_eq!(rows[0].conclusion, r_goal);
    assert_eq!(rows[1].conclusion, q_goal);
    assert_eq!(
        rows[0].working,
        format!("{rule} remainder({n}, {d}, {q}, {r})")
    );
    assert_eq!(
        rows[1].working,
        format!("{rule} quotient({n}, {d}, {q}, {r})")
    );
    let rows = candidates(&goal(q_goal));
    assert_eq!(
        rows[0].working,
        format!("{rule} quotient({n}, {d}, {q}, {r})")
    );
}

#[test]
fn negative_and_positive_floor_guards_select_their_exact_intervals() {
    let d = local("d");
    let r = application(Convention::Floor, false, local("n"), d.clone());
    let mut obligation = goal(equal(r.clone(), literal("0")));
    let cases = [
        (
            "neg",
            binary("$int.lt", d.clone(), literal("0")),
            binary("$int.lt", d.clone(), r.clone()),
            binary("$int.le", r.clone(), literal("0")),
        ),
        (
            "pos",
            binary("$int.lt", literal("0"), d.clone()),
            binary("$int.le", literal("0"), r.clone()),
            binary("$int.lt", r, d),
        ),
    ];
    for (label, sign, lower, upper) in cases {
        obligation.hypotheses.clear();
        obligation.hypotheses.insert(label.into(), sign);
        let rows = candidates(&obligation);
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[0].conclusion, lower);
        assert_eq!(rows[1].conclusion, upper);
        for (row, law) in rows.iter().zip(["lower", "upper"]) {
            assert_eq!(row.working, format!("floor {law}(n, d) from {label}"));
        }
        assert_eq!(rows[2].working, "floor identity(n, d)");
    }
}

#[test]
fn floor_needs_sign_for_bounds_and_truncation_offers_only_identity_for_symbolic_inputs() {
    for (c, keyword) in [(Convention::Trunc, "trunc"), (Convention::Floor, "floor")] {
        let remainder = application(c, false, local("n"), local("d"));
        let mut obligation = goal(equal(remainder, literal("0")));
        obligation
            .hypotheses
            .insert("nz".into(), different(local("d"), literal("0")));
        let rows = candidates(&obligation);
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].working, format!("{keyword} identity(n, d)"));
        if c == Convention::Trunc {
            obligation
                .instances
                .push(instance(vec![binary("$int.lt", local("d"), literal("0"))]));
            let rows = candidates(&obligation);
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].working, "trunc identity(n, d)");
        }
        let term = application(c, true, literal("-17"), literal("0"));
        let rows = candidates(&goal(equal(term, literal("0"))));
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[0].working, format!("{keyword} zero_quotient(-17, 0)"));
        assert_eq!(rows[1].working, format!("{keyword} zero_remainder(-17, 0)"));
        assert_eq!(rows[2].working, format!("{keyword} identity(-17, 0)"));
    }
}

#[test]
fn convention_is_part_of_pair_identity_but_the_search_cap_is_shared() {
    let kinds = [Convention::Trunc, Convention::Floor, Convention::Euclid];
    let mut terms = Vec::new();
    for d in ["-5", "-7", "-9"] {
        for c in kinds {
            terms.push(application(c, false, literal("-17"), literal(d)));
            terms.push(application(c, true, literal("-17"), literal(d)));
        }
    }
    let obligation = goal(Expr::App("all".into(), terms));
    let rows = candidates(&obligation);
    let remainders = rows
        .iter()
        .filter(|row| row.working.contains(" remainder("))
        .map(|row| row.working.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        remainders,
        [
            "trunc remainder(-17, -5, 3, -2)",
            "floor remainder(-17, -5, 3, -2)",
            "euclid remainder(-17, -5, 4, 3)",
            "trunc remainder(-17, -7, 2, -3)",
            "floor remainder(-17, -7, 2, -3)",
            "euclid remainder(-17, -7, 3, 4)",
            "trunc remainder(-17, -9, 1, -8)",
            "floor remainder(-17, -9, 1, -8)",
        ]
    );
    assert_eq!(rows.len(), 34);
}

fn proposal(spec: &str) -> Vec<String> {
    let input = format!("{spec}\nproof claim {{ close }}");
    let document = crate::parser::parse(&input).unwrap();
    let cases = caffeine_kernel::close_cases(&document.decls, "claim").unwrap();
    let goal = &cases[0].goal;
    division::prove(goal, &source_rows(goal), &mut |lines| {
        let source = format!("{spec}\nproof claim {{\n{}\nclose\n}}", lines.join("\n"));
        let parsed = crate::parser::parse(&source).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
        match caffeine_kernel::check(&parsed.decls, Some("claim")) {
            Ok(_) => true,
            Err(e) => panic!("the generated certificate failed replay:\n{source}\n{e:?}"),
        }
    })
    .expect("a checked division proposal")
}

#[test]
fn mixed_convention_values_replay_together() {
    let lines = proposal(
        "spec claim { show divTrunc(-17, -5) = 3 and modFloor(17, -5) = -3 and remEuclid(17, -5) = 2 }",
    );
    assert_eq!(lines.len(), 3);
    for (line, working) in lines.iter().zip([
        "trunc quotient(-17, -5, 3, -2)",
        "floor remainder(17, -5, -4, -3)",
        "euclid remainder(17, -5, -3, 2)",
    ]) {
        assert!(line.ends_with(working), "{line}");
    }
}

#[test]
fn a_guarded_floor_bound_replays_directly_and_in_a_weighted_refutation() {
    let lines = proposal(
        "spec claim(n: Int, d: Int) {
    neg: d < 0
    show d < modFloor(n, d) and modFloor(n, d) <= 0
}",
    );
    assert_eq!(lines.len(), 2);
    assert!(lines[0].ends_with("floor lower(n, d) from neg"));
    assert!(lines[1].ends_with("floor upper(n, d) from neg"));
    let weaker = proposal(
        "spec claim(n: Int, d: Int) {
    neg: d < 0
    show modFloor(n, d) <= 1
}",
    );
    assert_eq!(weaker.len(), 2);
    assert!(weaker[0].ends_with("floor upper(n, d) from neg"));
    assert!(weaker[1].contains("false by lin") && weaker[1].contains("@goal"));
}
