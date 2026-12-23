use super::*;

fn goal() -> Obligation {
    let doc = parse(
        "function sample(Int) -> Real
function to_real(Int) -> Real
function div(Real, Real) -> Real
data Flag = Off | On
function score(Flag) -> Real
spec demo(x: Real, y: Real, n: Int) { x >= y }
proof demo { close }",
    )
    .unwrap();
    close_cases(&doc.decls, "demo").unwrap().remove(0).goal
}

fn node(head: &str, kind: u64, range: &str, operands: Vec<Value>) -> Value {
    json!(["app", head, kind, range, operands])
}

fn real(head: &str) -> Value {
    node(head, ANUM, "Real", vec![])
}

fn local(head: &str, range: &str) -> Value {
    node(head, 49167, range, vec![])
}

fn name(head: &str) -> Expr {
    Expr::Name(head.into())
}

#[test]
fn classic_real_conflict_atoms_keep_their_real_ranks() {
    let scope = goal();
    // Shape of the three classic LRA atoms for the strict weighted example.
    let x = local("x", "Real");
    let y = local("y", "Real");
    let sum = node("+", 518, "Real", vec![x.clone(), y.clone()]);
    let neg = node("*", 521, "Real", vec![real("-1"), y]);
    let difference = node("+", 518, "Real", vec![x.clone(), neg]);
    for (atom, expected) in [
        (
            node(">=", 515, "Bool", vec![sum, real("1")]),
            binary(
                "$real.",
                "ge",
                binary("$real.", "add", name("x"), name("y")),
                name("$real.1/1"),
            ),
        ),
        (
            node("<=", 514, "Bool", vec![x, real("1")]),
            binary("$real.", "le", name("x"), name("$real.1/1")),
        ),
        (
            node("<=", 514, "Bool", vec![difference, real("1")]),
            binary(
                "$real.",
                "le",
                binary(
                    "$real.",
                    "add",
                    name("x"),
                    binary("$real.", "mul", name("$real.-1/1"), name("y")),
                ),
                name("$real.1/1"),
            ),
        ),
    ] {
        assert_eq!(read(&scope, &atom, 16), Some(expected));
    }
}

#[test]
fn exact_real_anums_and_closed_quotients_keep_distinct_typed_trees() {
    let scope = goal();
    for (text, value) in [
        ("0", "0/1"),
        ("-1", "-1/1"),
        ("-1/3", "-1/3"),
        ("2/5", "2/5"),
    ] {
        assert_eq!(
            read(&scope, &real(text), 16),
            Some(name(&format!("$real.{value}")))
        );
    }
    let negative_third = node("/", REAL_DIVISION, "Real", vec![real("-1"), real("3")]);
    assert_eq!(
        read(&scope, &negative_third, 16),
        Some(binary(
            "$real.",
            "div",
            name("$real.-1/1"),
            name("$real.3/1")
        ))
    );
    let fraction = node("/", REAL_DIVISION, "Real", vec![real("2/3"), real("5/7")]);
    assert_eq!(
        read(&scope, &fraction, 16),
        Some(binary(
            "$real.",
            "div",
            name("$real.2/3"),
            name("$real.5/7")
        ))
    );
    let negative_denominator = node("/", REAL_DIVISION, "Real", vec![real("1"), real("-2")]);
    assert_eq!(
        read(&scope, &negative_denominator, 16),
        Some(binary(
            "$real.",
            "div",
            name("$real.1/1"),
            name("$real.-2/1")
        ))
    );
    assert!(read(&scope, &negative_third, 1).is_none());
}

#[test]
fn minus_uses_the_observed_arity_and_typed_negative_one() {
    let scope = goal();
    for (domain, prefix, variable, minus_one, scalar) in [
        ("Real", "$real.", "x", "$real.-1/1", "$real.2/1"),
        ("Int", "$int.", "n", "$int.-1", "$int.2"),
    ] {
        let variable_node = local(variable, domain);
        let two = node("2", ANUM, domain, vec![]);
        let negative = binary(prefix, "mul", name(minus_one), name(variable));
        let unary = node("-", 520, domain, vec![variable_node.clone()]);
        let subtraction = node("-", 519, domain, vec![two.clone(), variable_node.clone()]);
        assert_eq!(read(&scope, &unary, 16), Some(negative.clone()));
        assert_eq!(
            read(&scope, &subtraction, 16),
            Some(binary(prefix, "add", name(scalar), negative))
        );
        let wrong_sub = node("-", 519, domain, vec![variable_node.clone()]);
        let wrong_neg = node("-", 520, domain, vec![two, variable_node]);
        assert!(read(&scope, &wrong_sub, 16).is_none());
        assert!(read(&scope, &wrong_neg, 16).is_none());
    }
}

#[test]
fn malformed_real_claims_are_rejected_at_their_own_node() {
    let scope = goal();
    let x = local("x", "Real");
    let one = real("1");
    let int = node("1", ANUM, "Int", vec![]);
    for invalid in [
        node("+", 518, "Real", vec![x.clone(), int.clone()]),
        node("*", 521, "Int", vec![x.clone(), one.clone()]),
        node("<", 516, "Real", vec![x.clone(), one.clone()]),
        node("<=", 514, "Bool", vec![x.clone(), int.clone()]),
        node("=", 258, "Bool", vec![x.clone(), int.clone()]),
        node(">", 516, "Bool", vec![x.clone(), one.clone()]),
        node("+", 521, "Real", vec![x.clone(), one.clone()]),
        node("+", 49167, "Real", vec![x.clone(), one.clone()]),
        node("div", 523, "Real", vec![x.clone(), one.clone()]),
        node("mod", 525, "Real", vec![x.clone(), one.clone()]),
        node("x", 2048, "Real", vec![]),
        node("x", 49167, "Int", vec![]),
        node("$real.add", 518, "Real", vec![x.clone(), one.clone()]),
        node(
            "$caffeine.user.div",
            522,
            "Real",
            vec![x.clone(), one.clone()],
        ),
        node("$caffeine.user.x", 49167, "Real", vec![]),
        node("1", ANUM, "Real", vec![x]),
        json!(["app", "1", ANUM, {"datatype":"Real"}, []]),
    ] {
        assert_eq!(read(&scope, &invalid, 16), None, "{invalid}");
    }
    for text in [
        "0/0", "1/0", "2/6", "1/1", "-0", "+1", "01", "0.5", "1/-2", "1/2/3",
    ] {
        assert!(read(&scope, &real(text), 16).is_none(), "{text}");
    }
}

#[test]
fn native_division_is_only_supported_on_direct_real_anums() {
    let scope = goal();
    let one = real("1");
    for invalid in [
        node("/", REAL_DIVISION, "Real", vec![one.clone(), real("0")]),
        node(
            "/",
            REAL_DIVISION,
            "Real",
            vec![one.clone(), local("x", "Real")],
        ),
        node(
            "/",
            REAL_DIVISION,
            "Real",
            vec![one.clone(), node("2", ANUM, "Int", vec![])],
        ),
        node("/", REAL_DIVISION, "Real", vec![one.clone()]),
        node(
            "/",
            REAL_DIVISION,
            "Real",
            vec![one.clone(), one.clone(), one.clone()],
        ),
        node("/", REAL_DIVISION, "Int", vec![one.clone(), one.clone()]),
        node("/", 523, "Real", vec![one.clone(), one.clone()]),
        node("/", 49167, "Real", vec![one.clone(), one]),
    ] {
        assert_eq!(read(&scope, &invalid, 16), None, "{invalid}");
    }
}

#[test]
fn opaque_real_terms_still_need_the_exact_source_rank() {
    let scope = goal();
    let n = local("n", "Int");
    let x = local("x", "Real");
    let y = local("y", "Real");
    let sample = node("sample", 49167, "Real", vec![n]);
    assert_eq!(
        read(&scope, &sample, 16),
        Some(Expr::App("sample".into(), vec![name("n")]))
    );
    let user = node(
        "$caffeine.user.div",
        49167,
        "Real",
        vec![x.clone(), y.clone()],
    );
    assert_eq!(
        read(&scope, &user, 16),
        Some(Expr::App("div".into(), vec![name("x"), name("y")]))
    );
    let raw = node("div", 49167, "Real", vec![x.clone(), y]);
    let wrong_sort = node("sample", 49167, "Real", vec![x]);
    assert!(read(&scope, &raw, 16).is_none());
    assert!(read(&scope, &wrong_sort, 16).is_none());

    let direct = json!(["app", "Off", 2048, {"datatype":"Flag"}, []]);
    let atom = node("score", 49167, "Real", vec![direct.clone()]);
    assert_eq!(
        read(&scope, &atom, 16),
        Some(Expr::App("score".into(), vec![name("Off")]))
    );
    let mut malformed = direct;
    malformed[3]["unknown"] = json!(true);
    assert!(read(&scope, &node("score", 49167, "Real", vec![malformed]), 16).is_none());
}

#[test]
fn user_conversion_spellings_must_be_aliased_in_an_observation() {
    let scope = goal();
    let app = |head| node(head, 49167, "Real", vec![local("n", "Int")]);
    assert!(read(&scope, &app("to_real"), 16).is_none());
    assert_eq!(
        read(&scope, &app("$caffeine.user.to_real"), 16),
        Some(Expr::App("to_real".into(), vec![name("n")]))
    );
}
