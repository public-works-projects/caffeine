use super::*;
use crate::Theory;
use crate::syntax::{Decl, DeclKind};

mod totalized;

const POS: Pos = Pos { line: 1, column: 1 };

fn theory() -> Theory {
    let mut theory = Theory::default();
    for (name, kind) in [
        ("Int", DeclKind::Sort),
        ("$int.0", DeclKind::Function(Vec::new(), "Int".into())),
        ("$int.ge", binary("Bool")),
        ("$int.le", binary("Bool")),
        ("$int.mul", binary("Int")),
    ] {
        let decl = Decl {
            sort_params: Vec::new(),
            name: name.into(),
            pos: POS,
            kind,
        };
        theory.env.declare(&decl, |_| false).unwrap();
    }
    theory
}

fn binary(result: &str) -> DeclKind {
    DeclKind::Function(vec!["Int".into(), "Int".into()], result.into())
}

fn name(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn app(head: &str, a: Expr, b: Expr) -> Expr {
    Expr::App(head.into(), vec![a, b])
}

fn equal(a: Expr, b: Expr) -> Expr {
    Expr::Eq(Box::new(a), Box::new(b))
}

fn bound(relation: &str, var: &str) -> Expr {
    app(relation, name(var), name("$int.0"))
}

fn lower(scope: &Context<'_>, formula: &Expr) -> Term {
    scope.theory.formula(formula, &scope.locals, POS).unwrap()
}

fn scope(theory: &Theory) -> Context<'_> {
    let mut scope = Context {
        theory,
        locals: BTreeMap::from([("x".into(), "Int".into()), ("y".into(), "Int".into())]),
        proofs: BTreeMap::new(),
        premise_order: Vec::new(),
        arm_heads: Default::default(),
        group: None,
    };
    for (label, formula) in [
        ("nonpositive_x", bound("$int.le", "x")),
        ("nonnegative_y", bound("$int.ge", "y")),
    ] {
        scope.proofs.insert(label.into(), lower(&scope, &formula));
    }
    scope
}

fn step(name: &str, conclusion: Expr, rule: A) -> ArithmeticStep {
    ArithmeticStep {
        pos: POS,
        name: name.into(),
        conclusion,
        rule,
    }
}

fn lin(weight: &str, label: &str) -> A {
    A::Lin(vec![(weight.into(), label.into())])
}

fn check_steps(
    checker: &mut Arithmetic,
    scope: &Context<'_>,
    steps: impl IntoIterator<Item = (ArithmeticStep, bool)>,
) {
    let applications = [Some(scope.proofs["nonpositive_x"].clone())];
    for (step, private) in steps {
        match checker.check(scope, &applications, &step) {
            Ok(_) => assert_eq!(checker.depends_on_goal(&step.name), private, "{step:?}"),
            Err(UseError::Malformed(error)) => panic!("{step:?}: {}", error.message),
            Err(UseError::Limit) => panic!("{step:?}: unexpected budget failure"),
        }
    }
}

#[test]
fn all_referenced_rows_contribute_to_goal_dependence() {
    let theory = theory();
    let scope = scope(&theory);
    let result = bound("$int.ge", "x");
    let goal = Term::negate(lower(&scope, &result));
    let mut checker = Arithmetic::new(&goal);
    let reflexivity = equal(name("x"), name("x"));
    let square = app("$int.mul", name("x"), name("x"));
    let product = app("$int.mul", name("x"), name("y"));
    check_steps(
        &mut checker,
        &scope,
        [
            (step("plain", reflexivity.clone(), A::Norm), false),
            (
                step("applied", bound("$int.le", "x"), lin("1", "@1")),
                false,
            ),
            (
                step(
                    "square",
                    app("$int.ge", square, name("$int.0")),
                    A::Square(name("x")),
                ),
                false,
            ),
            (step("zero", reflexivity.clone(), lin("0", "@goal")), true),
            (
                step("round", result, A::Round("@goal".into(), "1".into())),
                true,
            ),
            (
                step(
                    "product",
                    app("$int.ge", product, name("$int.0")),
                    A::Product("nonnegative_y".into(), "round".into()),
                ),
                true,
            ),
            (
                step(
                    "same",
                    equal(name("x"), name("$int.0")),
                    A::Antisymm("applied".into(), "round".into()),
                ),
                true,
            ),
            (
                step(
                    "scaled",
                    reflexivity,
                    A::Scale("same".into(), name("$int.0")),
                ),
                true,
            ),
        ],
    );
}

#[test]
fn direct_goal_reference_is_detected_only_in_rule_reference_positions() {
    for (rule, expected) in [
        (A::Norm, false),
        (A::Square(name("@goal")), false),
        (lin("@goal", "prior"), false),
        (lin("0", "@goal"), true),
        (
            A::Lin(vec![
                ("1".into(), "@1".into()),
                ("0".into(), "@goal".into()),
            ]),
            true,
        ),
        (A::Round("@goal".into(), "2".into()), true),
        (A::Round("prior".into(), "@goal".into()), false),
        (A::Scale("@goal".into(), name("x")), true),
        (A::Scale("prior".into(), name("@goal")), false),
        (A::Product("@goal".into(), "prior".into()), true),
        (A::Product("prior".into(), "@goal".into()), true),
        (A::Product("prior".into(), "other".into()), false),
        (A::Antisymm("@goal".into(), "prior".into()), true),
        (A::Antisymm("prior".into(), "@goal".into()), true),
        (A::Antisymm("prior".into(), "other".into()), false),
    ] {
        let item = step("row", Expr::False, rule);
        assert_eq!(item.references_goal(), expected, "{item:?}");
    }
}

#[test]
fn reset_preserves_ordinary_rows_and_budgets_and_retires_private_labels() {
    let theory = theory();
    let mut scope = scope(&theory);
    let old_bound = bound("$int.ge", "x");
    let new_bound = bound("$int.ge", "y");
    let mut checker = Arithmetic::new(&Term::negate(lower(&scope, &old_bound)));
    let reflexivity = equal(name("x"), name("x"));
    check_steps(
        &mut checker,
        &scope,
        [
            (step("plain", reflexivity.clone(), A::Norm), false),
            (step("private", old_bound.clone(), lin("1", "@goal")), true),
            (step("copied", old_bound.clone(), lin("1", "private")), true),
        ],
    );
    assert_eq!(checker.private_labels, ["private", "copied"]);
    let budget = (checker.steps, checker.references, checker.nodes);
    checker.reset_goal(&Term::negate(lower(&scope, &new_bound)));
    assert!(checker.private_labels.is_empty());
    assert_eq!((checker.steps, checker.references, checker.nodes), budget);
    for retired in ["private", "copied"] {
        assert!(checker.has_label(retired));
        assert!(!checker.depends_on_goal(retired));
        let reused = step(retired, reflexivity.clone(), A::Norm);
        assert!(matches!(
            checker.check(&scope, &[], &reused),
            Err(UseError::Malformed(error)) if error.message.contains("repeated arithmetic label")
        ));
        // A retired label must not fall through to a premise with that name.
        scope
            .proofs
            .insert(retired.into(), lower(&scope, &old_bound));
        let leaked = step("leaked", old_bound.clone(), lin("1", retired));
        assert!(matches!(
            checker.check(&scope, &[], &leaked),
            Err(UseError::Malformed(error)) if error.message.contains("earlier ground fact")
        ));
        assert!(!checker.has_label("leaked"));
    }
    check_steps(
        &mut checker,
        &scope,
        [
            (step("from_plain", reflexivity, lin("1", "plain")), false),
            (step("new_goal", new_bound, lin("1", "@goal")), true),
        ],
    );
    assert_eq!(checker.private_labels, ["new_goal"]);
    let budget = (checker.steps, checker.references, checker.nodes);
    for _ in 0..8 {
        checker.reset_goal(&Term::negate(lower(&scope, &old_bound)));
        assert!(checker.private_labels.is_empty());
        assert_eq!((checker.steps, checker.references, checker.nodes), budget);
        for retired in ["private", "copied", "new_goal"] {
            assert!(checker.has_label(retired));
            assert!(!checker.depends_on_goal(retired));
        }
    }
    for invalid in ["", "@goal", "@1"] {
        let item = step(invalid, equal(name("x"), name("x")), A::Norm);
        assert!(matches!(
            checker.check(&scope, &[], &item),
            Err(UseError::Malformed(error)) if error.message.contains("invalid or repeated arithmetic label")
        ));
        assert!(!checker.has_label(invalid));
    }
    check_steps(
        &mut checker,
        &scope,
        [(
            step(
                "still_plain",
                equal(name("x"), name("x")),
                lin("1", "from_plain"),
            ),
            false,
        )],
    );
}

fn check_hidden(checker: &mut Arithmetic, scope: &Context<'_>, labels: &[&str]) {
    for &label in labels {
        assert!(checker.has_label(label));
        assert!(!checker.depends_on_goal(label));
        let item = step("attempt", equal(name("x"), name("x")), lin("0", label));
        assert!(matches!(
            checker.check(scope, &[], &item),
            Err(UseError::Malformed(error)) if error.message.contains("earlier ground fact")
        ));
    }
}

#[test]
fn child_goal_resets_preserve_suspended_rows_until_the_main_goal_resumes() {
    let theory = theory();
    let mut scope = scope(&theory);
    let main_bound = bound("$int.ge", "x");
    let child_bound = bound("$int.ge", "y");
    let main_goal = Term::negate(lower(&scope, &main_bound));
    let child_goal = Term::negate(lower(&scope, &child_bound));
    let reflexivity = equal(name("x"), name("x"));
    let mut checker = Arithmetic::new(&main_goal);
    check_steps(
        &mut checker,
        &scope,
        [
            (step("ordinary", reflexivity.clone(), A::Norm), false),
            (step("outer", main_bound, lin("1", "@goal")), true),
            (
                step("outer_copy", reflexivity.clone(), lin("0", "outer")),
                true,
            ),
        ],
    );
    let budget = (checker.steps, checker.references, checker.nodes);
    checker.suspend_goal();
    let mut sibling = checker.clone();
    checker.reset_goal(&child_goal);
    assert_eq!((checker.steps, checker.references, checker.nodes), budget);

    let collision = step("outer_copy", reflexivity.clone(), A::Norm);
    assert!(matches!(
        checker.check(&scope, &[], &collision),
        Err(UseError::Malformed(error)) if error.message.contains("repeated arithmetic label")
    ));
    scope
        .proofs
        .insert("outer_copy".into(), lower(&scope, &reflexivity));
    check_hidden(&mut checker, &scope, &["outer", "outer_copy"]);
    scope.proofs.remove("outer_copy");

    check_steps(
        &mut checker,
        &scope,
        [
            (step("child", child_bound, lin("1", "@goal")), true),
            (
                step("ordinary_copy", reflexivity.clone(), lin("1", "ordinary")),
                false,
            ),
        ],
    );
    checker.reset_goal(&Term::negate(lower(&scope, &bound("$int.le", "x"))));
    check_hidden(&mut checker, &scope, &["outer", "outer_copy", "child"]);

    let budget = (checker.steps, checker.references, checker.nodes);
    checker.reset_goal(&main_goal);
    checker.resume_goal();
    assert_eq!((checker.steps, checker.references, checker.nodes), budget);
    assert!(checker.depends_on_goal("outer"));
    check_hidden(&mut checker, &scope, &["child"]);
    check_steps(
        &mut checker,
        &scope,
        [
            (
                step("restored", reflexivity.clone(), lin("1", "outer_copy")),
                true,
            ),
            (
                step("still_ordinary", reflexivity, lin("1", "ordinary_copy")),
                false,
            ),
        ],
    );
    checker.reset_goal(&main_goal);
    check_hidden(
        &mut checker,
        &scope,
        &["outer", "outer_copy", "child", "restored"],
    );

    assert!(!sibling.has_label("child"));
    sibling.reset_goal(&main_goal);
    sibling.resume_goal();
    assert!(sibling.depends_on_goal("outer_copy"));
}

#[test]
#[should_panic(expected = "restore the suspended arithmetic goal before resuming it")]
fn a_suspended_refutation_cannot_resume_under_another_goal() {
    let theory = theory();
    let scope = scope(&theory);
    let main = lower(&scope, &bound("$int.ge", "x"));
    let child = lower(&scope, &bound("$int.ge", "y"));
    let mut checker = Arithmetic::new(&main);
    checker.suspend_goal();
    checker.reset_goal(&child);
    checker.resume_goal();
}

#[test]
fn euclid_checks_both_operands_before_lowering_or_publishing() {
    use crate::syntax::{DivisionLaw, DivisionStep};
    let theory = theory();
    let scope = scope(&theory);
    let goal = lower(&scope, &bound("$int.ge", "x"));
    let mut checker = Arithmetic::new(&goal);
    let wide = Expr::App(
        "undeclared".into(),
        vec![Expr::False; super::super::USE_NODES],
    );
    let small = name("x");
    for trees in [
        [&wide, &small, &small],
        [&small, &wide, &small],
        [&small, &small, &wide],
    ] {
        assert!(matches!(
            operands::preflight(trees, checker.nodes, POS),
            Err(UseError::Limit)
        ));
    }
    let rule = A::Division(Box::new(DivisionStep {
        convention: crate::syntax::division::Convention::Euclid,
        law: DivisionLaw::Lower,
        dividend: small,
        divisor: wide,
        guard: None,
    }));
    let item = step("huge", name("unknown"), rule);
    assert!(matches!(
        checker.check(&scope, &[], &item),
        Err(UseError::Limit)
    ));
    assert!(!checker.has_label("huge"));
    assert_eq!(checker.nodes, super::super::USE_NODES);
    check_steps(
        &mut checker,
        &scope,
        [(step("next", equal(name("x"), name("x")), A::Norm), false)],
    );
}
