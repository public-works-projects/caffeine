use super::parse;
use caffeine_kernel::{check, syntax::DeclKind};

const LENGTH: &str = "data List = nil | cons(Int, List)
function len(List) -> Int
spec len_nil() { len(nil) = 0 }
spec len_cons(x: Int, t: List) { len(cons(x, t)) = 1 + len(t) }
defined len by len_nil, len_cons
";

#[test]
fn named_specs_are_admitted_as_a_single_recursive_definition() {
    let source = format!(
        "{LENGTH}\
spec size {{ len(cons(42, nil)) = 1 + 0 }}
proof size {{
    use len_cons(42, nil)
    use len_nil
    close
}}
"
    );
    let document = parse(&source).unwrap();
    let definition = document.decls.iter().find(|d| d.name == "len").unwrap();
    let DeclKind::Def(params, output, clauses) = &definition.kind else {
        unreachable!()
    };
    assert_eq!(params[0].sort, "List");
    assert_eq!(output, "Int");
    assert_eq!(clauses.len(), 2);
    assert!(
        !document
            .decls
            .iter()
            .any(|d| matches!(d.name.as_str(), "len_nil" | "len_cons"))
    );
    let report = check(&document.decls, Some("size")).unwrap().remove(0);
    assert_eq!(report.direct, ["len_cons", "len_nil"]);
    assert!(report.axioms.is_empty());
}

#[test]
fn direct_equation_has_the_same_rank_and_body_as_shorthand() {
    let explicit = parse("function double(Int) -> Int\ndefined double by double_eq\nspec double_eq(a: Int) { double(a) = a + a }\ntheorem admitted { show true close }").unwrap();
    let shorthand = parse("def double(n: Int) -> Int { double(a) = a + a }").unwrap();
    let shape = |doc: super::super::Document| {
        let d = doc.decls.into_iter().find(|d| d.name == "double").unwrap();
        let DeclKind::Def(params, output, mut equations) = d.kind else {
            unreachable!()
        };
        let equation = equations.pop().unwrap();
        (
            params.into_iter().map(|p| p.sort).collect::<Vec<_>>(),
            output,
            equation.lhs,
            equation.rhs,
        )
    };
    check(&explicit.decls, None).unwrap();
    assert_eq!(shape(explicit), shape(shorthand));
}

const MIXED: &str = "data Cell = Nil | Pick(Int, Bool, Cell)
function sum(Bool, Cell, Int) -> Int
spec sum_Nil(flag: Bool, z: Int) { sum(flag, Nil, z) = z }
spec sum_Pick(flag: Bool, x: Int, on: Bool, t: Cell, z: Int) {
    sum(flag, Pick(x, on, t), z) = sum(on, t, x)
}
defined sum by sum_Nil, sum_Pick
";

#[test]
fn parameter_order_matches_the_traversal_of_each_lhs() {
    let document = parse(&format!("{MIXED}theorem admitted {{ show true close }}")).unwrap();
    check(&document.decls, None).unwrap();
    for (header, message) in [
        (
            "on: Bool, x: Int, flag: Bool, t: Cell, z: Int",
            "pattern names and sorts in order",
        ),
        (
            "flag: Bool, x: Bool, on: Bool, t: Cell, z: Int",
            "pattern names and sorts in order",
        ),
        (
            "flag: Bool, x: Int, on: Bool, t: Cell",
            "pattern names and sorts in order",
        ),
        (
            "flag: Bool, x: Int, on: Bool, t: Cell, z: Int, extra: Int",
            "pattern names and sorts in order",
        ),
    ] {
        let source = MIXED.replace("flag: Bool, x: Int, on: Bool, t: Cell, z: Int", header);
        reject(&source, message);
    }
}

#[test]
fn conflicting_or_unrelated_specs_cannot_justify_a_definition() {
    for (source, message) in [
        (
            LENGTH.replace("len_nil, len_cons", "len_nil, len_nil"),
            "already has a justification",
        ),
        (
            LENGTH.replace("len_nil", "zero_length"),
            "canonical spec name `len_nil`",
        ),
        (
            LENGTH.replace("len_cons", "len_eq"),
            "canonical spec name `len_cons`",
        ),
        (
            LENGTH.replace("len_nil, len_cons", "len_nil, absent"),
            "no spec named `absent`",
        ),
        (
            LENGTH.replace("len(cons(x, t))", "other(cons(x, t))"),
            "apply `len`",
        ),
        (
            LENGTH.replace("len(cons(x, t))", "len(cons(x, t), 0)"),
            "to 1 arguments",
        ),
        (
            LENGTH.replace("len(cons(x, t))", "len(cons(x))"),
            "expects 2 fields",
        ),
        (
            LENGTH.replace("len(cons(x, t))", "len(cons(x, cons(x, t)))"),
            "flat constructor",
        ),
        (
            format!("{LENGTH}todo len_nil"),
            "already has a justification",
        ),
        (
            format!("{LENGTH}postulate len_cons"),
            "already has a justification",
        ),
        (
            format!("{LENGTH}proof len_cons {{ close }}"),
            "already has a justification",
        ),
    ] {
        reject(&source, message);
    }
}

#[test]
fn a_group_requires_one_earlier_fresh_function_and_plain_equations() {
    for (source, message) in [
        (
            "spec zero_eq() { zero() = 0 }\ndefined zero by zero_eq",
            "earlier function declaration",
        ),
        (
            "constant zero: Int\nspec zero_eq() { zero = 0 }\ndefined zero by zero_eq",
            "earlier function declaration",
        ),
        (
            "spec zero_eq() { zero() = 0 }\nfunction zero() -> Int\ndefined zero by zero_eq",
            "before spec `zero_eq`",
        ),
        (
            "function f(Int) -> Int\nfunction f(Int) -> Int\nspec f_eq(x: Int) { f(x) = x }\ndefined f by f_eq",
            "already declared",
        ),
        (
            "function f(Int) -> Int\nspec f_eq(x: Int) {\n    h: true\n    show f(x) = x\n}\ndefined f by f_eq",
            "cannot have premises",
        ),
        (
            "function f(Int) -> Int\nspec f_eq(x: Int) { true }\ndefined f by f_eq",
            "must be an equality",
        ),
        (
            "function f(Int) -> Bool\nspec f_eq(x: Int) { f(x) = (forall y: Int. x = y) }\ndefined f by f_eq",
            "generates direction specs",
        ),
    ] {
        reject(source, message);
    }
}

#[test]
fn lowered_groups_still_need_kernel_admission() {
    for (source, expected) in [
        (LENGTH.replace("1 + len(t)", "true"), "expected sort"),
        (
            LENGTH.replace("1 + len(t)", "len(cons(x, t))"),
            "immediate recursive child",
        ),
        (
            LENGTH
                .replace("spec len_nil() { len(nil) = 0 }\n", "")
                .replace("len_nil, len_cons", "len_cons"),
            "missing a case",
        ),
    ] {
        let doc = parse(&source).unwrap();
        let error = check(&doc.decls, None).unwrap_err();
        assert!(error.message.contains(expected), "{source}\n{error:?}");
    }
}

fn reject(source: &str, message: &str) {
    let error = parse(source).unwrap_err();
    assert!(error.message.contains(message), "{source}\n{error:?}");
}
