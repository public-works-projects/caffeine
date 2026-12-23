use super::{app, name, number, obligation, suggest};
use crate::{parser, session::arithmetic::decrease};
use caffeine_kernel::{Obligation, check, close_cases, syntax::Expr};
use std::collections::BTreeSet;

fn propose(goal: &Obligation) -> Vec<String> {
    decrease(goal, &mut BTreeSet::new())
}

fn or(a: Expr, b: Expr) -> Expr {
    Expr::Or(Box::new(a), Box::new(b))
}

fn not(expr: Expr) -> Expr {
    Expr::Imp(Box::new(expr), Box::new(Expr::False))
}

fn and(a: Expr, b: Expr) -> Expr {
    not(or(not(a), not(b)))
}

#[test]
fn weighted_ambient_use_and_named_premise_replay_with_the_original_target() {
    let source = "spec hy(y: Int, z: Int) { y >= 3 * z + 2 }
postulate hy
spec demo(x: Int, y: Int, z: Int) {
    hx: x >= 2 * y + 2
    show x >= 6 * z + 6
}
proof demo {
    use hy(y, z)
    close
}";
    let document = parser::parse(source).unwrap();
    assert!(check(&document.decls, None).is_err());
    let goal = close_cases(&document.decls, "demo").unwrap().remove(0).goal;
    let lines = propose(&goal);
    assert_eq!(
        lines,
        ["arith working1: (x >= ((6 * z) + 6)) by lin 2 @1, 1 hx"]
    );
    let proposed = parser::parse(&parser::insert(source, &document.slots[0], &lines)).unwrap();
    check(&proposed.decls, None).unwrap();
}

#[test]
fn normalization_preserves_strict_direction_and_allocates_fresh_labels() {
    let strict = app("gt", app("add", name("x"), number(1)), name("x"));
    let eq = Expr::Eq(
        Box::new(app("add", name("y"), number(2))),
        Box::new(app("add", number(2), name("y"))),
    );
    let mut goal = obligation(vec![], and(strict, eq));
    goal.locals.insert("working2".into(), "Int".into());
    let mut reserved = BTreeSet::from(["working3".into()]);
    let result = decrease(&goal, &mut reserved);
    assert_eq!(
        result,
        [
            "arith working4: ((x + 1) > x) by norm",
            "arith working5: ((y + 2) = (2 + y)) by norm",
        ]
    );
    assert_eq!(
        reserved,
        ["working3", "working4", "working5"]
            .map(str::to_owned)
            .into()
    );
    assert!(decrease(&goal, &mut reserved)[0].starts_with("arith working6:"));
}

#[test]
fn equality_premises_keep_signed_weights() {
    let eq = Expr::Eq(Box::new(name("x")), Box::new(name("y")));
    let bound = app("le", name("x"), name("y"));
    let goal = obligation(vec![("same", eq)], bound);
    assert_eq!(propose(&goal), ["arith working2: (x <= y) by lin -1 same"]);

    let eq = Expr::Eq(Box::new(name("x")), Box::new(number(0)));
    assert!(
        propose(&obligation(
            vec![("bound", app("le", name("x"), number(0)))],
            eq
        ))
        .is_empty()
    );
}

#[test]
fn a_zero_or_doubled_synthetic_coefficient_does_not_emit_a_row() {
    let inconsistent = obligation(
        vec![
            ("lower", app("ge", name("x"), number(1))),
            ("upper", app("le", name("x"), number(0))),
        ],
        app("ge", name("y"), number(0)),
    );
    let doubled = obligation(
        vec![(
            "bound",
            app("ge", app("mul", number(2), name("x")), number(1)),
        )],
        app("ge", name("x"), number(1)),
    );
    for (goal, old_line) in [
        (inconsistent, "by lin 1 lower, 1 upper"),
        (doubled, "by lin 2 @goal, 1 bound"),
    ] {
        let old = suggest(&goal, &[], &[], None, |_| true).unwrap().0;
        assert!(old[0].ends_with(old_line), "{old:?}");
        assert!(propose(&goal).is_empty());
    }
}

#[test]
fn duplicate_and_already_visible_atoms_do_not_generate_extra_rows() {
    let visible = app("ge", name("x"), number(0));
    let provable = app("lt", name("y"), app("add", name("y"), number(1)));
    let goal = obligation(
        vec![("$check.0", visible.clone())],
        or(
            and(visible, provable.clone()),
            or(provable, name("unknown")),
        ),
    );
    assert_eq!(propose(&goal), ["arith working2: (y < (y + 1)) by norm"]);
}

#[test]
fn unnameable_guards_and_unsupported_rows_cannot_supply_references() {
    let target = app("ge", name("x"), number(0));
    let equivalent = app("ge", app("add", name("x"), number(1)), number(1));
    let mut goal = obligation(
        vec![
            ("$guard.0", equivalent.clone()),
            ("double_negated", not(not(equivalent.clone()))),
            ("@goal", equivalent),
            ("invalid_sort", app("ge", name("flag"), number(0))),
        ],
        target,
    );
    goal.locals.insert("flag".into(), "Bool".into());
    assert!(propose(&goal).is_empty());
    goal.goal = app("ge", name("flag"), name("flag"));
    assert!(propose(&goal).is_empty());
    let target = not(app("lt", name("x"), name("x")));
    assert!(propose(&obligation(vec![], target)).is_empty());
}

#[test]
fn boolean_and_arithmetic_work_are_bounded() {
    let atom = app("le", name("x"), name("x"));
    let sixteen = (1..16).fold(atom.clone(), |expr, _| or(expr, atom.clone()));
    assert_eq!(propose(&obligation(vec![], sixteen.clone())).len(), 1);
    assert!(propose(&obligation(vec![], or(sixteen, atom))).is_empty());
    let deep = (0..32).fold(name("x"), |expr, _| app("add", expr, number(0)));
    assert!(propose(&obligation(vec![], app("ge", deep, name("x")))).is_empty());
}
