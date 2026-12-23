#![forbid(unsafe_code)]

use caffeine_front::service::{check_source, scope_source};
use serde_json::{Value, json};

const SOURCE: &str = include_str!("../../examples/polymorphic.caf");

#[test]
fn dependencies_and_warnings_follow_the_scheme_through_explicit_uses() {
    for (form, key) in [("postulate", "postulates"), ("todo", "todo")] {
        let source = SOURCE.replace("postulate id", &format!("{form} id"));
        let check: Value = serde_json::from_str(&check_source(&source)).unwrap();
        assert_eq!(check["checked"], true, "{check}");
        for spec in ["seeded", "integer", "boolean"] {
            assert_eq!(check["assumptions"][spec][key], json!(["id"]), "{check}");
        }
        let warnings = check["warnings"].as_array().unwrap();
        assert!(
            !warnings.iter().any(|w| w.to_string().contains("allow id")),
            "{check}"
        );
    }
}

#[test]
fn cursor_keeps_the_applied_head_and_only_the_term_operands() {
    let at = SOURCE.find("use id[Int](n)").unwrap() + "use id[Int](n)".len();
    let scope: Value = serde_json::from_str(&scope_source(SOURCE, at)).unwrap();
    assert_eq!(scope["status"], "scope", "{scope}");
    let fact = &scope["facts"][0];
    assert_eq!(fact["use_name"], "id[Int]");
    assert_eq!(fact["arguments"], json!(["n"]));
    assert!(fact["text"].as_str().unwrap().contains("f[Int,Int](n)"));
    assert!(fact["licensed_by"].is_null());
}

#[test]
fn a_dependency_reserves_its_own_rigid_names_in_the_callers_report() {
    let src = "predicate p[A](A)
spec ax[v0](x: v0) { p[v0](x) }
postulate ax
spec demo(x: Int) { p[Int](x) }
proof demo {
    use ax[Int](x)
    close
}";
    let doc = caffeine_front::parser::parse(src).unwrap();
    let reports = caffeine_kernel::check(&doc.decls, None).unwrap();
    assert_eq!(
        reports[0].dependencies,
        ["axiom ax : [v0] (forall v1: v0. p[v0](v1))"]
    );
    let cases = caffeine_kernel::close_cases(&doc.decls, "demo").unwrap();
    let caffeine_kernel::syntax::Expr::Forall(p, _) = &cases[0].goal.globals["ax"] else {
        panic!("expected quantified statement")
    };
    assert_eq!(p.name, "v1");
}

#[test]
fn a_sort_tuple_has_bounded_width_in_source_and_direct_inputs() {
    use caffeine_kernel::syntax::Applied;
    let mut params = (0..Applied::MAX_ARITY)
        .map(|i| format!("A{i}"))
        .collect::<Vec<_>>();
    let source = |params: &[String]| {
        format!(
            "spec {} {{ true }}\nproof x {{ close }}",
            Applied::key("x", params)
        )
    };
    let mut doc = caffeine_front::parser::parse(&source(&params)).unwrap();
    caffeine_kernel::check(&doc.decls, None).unwrap();
    params.push("extra".into());
    assert!(caffeine_front::parser::parse(&source(&params)).is_err());
    assert!(Applied::parse(&Applied::key("x", &params)).is_none());
    doc.decls[0].sort_params = params;
    assert!(caffeine_kernel::check(&doc.decls, None).is_err());
}

#[test]
fn the_open_sequent_also_reserves_rigid_names() {
    let src = "predicate p[A](A)
spec demo[v0] { forall x: v0. p[v0](x) }
proof demo { close }";
    let doc = caffeine_front::parser::parse(src).unwrap();
    let cases = caffeine_kernel::close_cases(&doc.decls, "demo").unwrap();
    assert!(cases[0].goal.original.contains("forall v1: v0"));
}
