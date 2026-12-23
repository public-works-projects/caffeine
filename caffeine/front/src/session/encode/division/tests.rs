use super::super::{Formula, Prepared, Ranks, Scope, SortNames, SortView, Text};
use super::Expr;
use std::collections::BTreeSet;

fn real_division(n: Expr, d: Expr) -> Expr {
    Expr::App("$real.div".into(), vec![n, d])
}

fn name(spelling: &str) -> Expr {
    Expr::Name(spelling.into())
}

fn encode(expr: &Expr, trigger: bool, snapshot: bool) -> Result<Text, String> {
    let names = BTreeSet::new();
    let patterns = Prepared::default();
    let ranks = Ranks::default();
    let mut used = 0;
    let mut formula = Formula::new(&names, &names, "", &[], &patterns, &ranks, &mut used);
    let sorts = SortNames::new();
    let view = SortView {
        native: &sorts,
        source: &sorts,
        metadata: snapshot,
    };
    formula.expr(expr, &Scope::new(), !trigger, true, &view)
}

#[test]
fn real_division_exports_fixed_zero_and_exact_nonzero_literals() {
    for (divisor, smt, caffeine) in [
        ("$real.0/1", "0.0", "0.0"),
        ("$real.3/1", "(/ x 3.0)", "divReal(x, 3.0)"),
        ("$real.-3/1", "(/ x -3.0)", "divReal(x, -3.0)"),
        (
            "$real.1/3",
            "(/ x (/ 1.0 3.0))",
            "divReal(x, divReal(1.0, 3.0))",
        ),
    ] {
        let text = encode(&real_division(name("x"), name(divisor)), false, true).unwrap();
        assert_eq!(text.smt, smt);
        assert_eq!(text.caffeine, caffeine);
    }
}

#[test]
fn unknown_real_divisor_has_visible_typed_zero_guard() {
    let quotient = real_division(name("x"), name("y"));
    let snapshot = encode(&quotient, false, true).unwrap();
    assert_eq!(snapshot.smt, "(ite (= y 0.0) 0.0 (/ x y))");
    assert_eq!(
        snapshot.caffeine,
        "(if (y = 0.0) then 0.0 else divReal(x, y))"
    );
    let schematic = encode(&quotient, false, false).unwrap();
    assert_eq!(schematic.smt, snapshot.smt);
    assert_eq!(schematic.caffeine, "divReal(x, y)");
}

#[test]
fn real_division_inside_trigger_requires_native_nonzero_literal() {
    let trigger = |divisor| Expr::App("P".into(), vec![real_division(name("x"), name(divisor))]);
    let native = encode(&trigger("$real.3/1"), true, true).unwrap();
    assert_eq!(native.smt, "(P (/ x 3.0))");
    for divisor in ["y", "$real.0/1"] {
        let Err(error) = encode(&trigger(divisor), true, true) else {
            panic!("A division rewrite entered a trigger");
        };
        assert!(error.contains("Trigger contains divReal"), "{error}");
    }
}

#[test]
fn repeated_unknown_denominators_use_the_shared_expansion_budget() {
    let quotient = (0..20).fold(name("y"), |d, _| real_division(name("x"), d));
    let Err(error) = encode(&quotient, false, true) else {
        panic!("Real division expanded beyond the query budget");
    };
    assert!(error.contains("Real division expansion"), "{error}");
}
