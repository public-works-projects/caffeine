use super::{app, named, parse};
use caffeine_kernel::syntax::{DeclKind, Expr, ordering};
use serde_json::json;

const NAMES: [&str; 5] = ["Ordering", "Less", "Equal", "Greater", "compare"];

#[test]
fn ordering_spellings_are_reserved_for_declarations_and_term_binders() {
    for name in NAMES {
        for source in [
            format!("sort {name}"),
            format!("constant {name}: Int"),
            format!("function {name}(Int) -> Int"),
            format!("predicate {name}(Int)"),
            format!("data {name} = Other"),
            format!("data Outcome = {name}"),
            format!("def {name}(x: Int) -> Int {{ {name}(x) = x }}"),
            format!("spec {name} {{ true }}\ntodo {name}"),
            format!("function sample[{name}]({name}) -> {name}"),
            format!("spec demo({name}: Int) {{ true }}\ntodo demo"),
            format!("spec demo {{ forall {name}: Int. true }}\ntodo demo"),
            format!(
                "spec demo {{\n    spec {name}(x: Int) {{ true }}\n    show true\n}}\ntodo demo"
            ),
        ] {
            assert_rename(&source, name);
        }
    }
}

#[test]
fn ordering_spellings_cannot_bind_witnesses_or_match_fields() {
    assert_rename(
        "spec demo { true }\nproof demo {\n    use witness with compare\n    close\n}",
        "compare",
    );
    assert_rename(
        "data Tree = Leaf | Branch(Tree)
spec demo(x: Tree) { true }
proof demo {
    match x { Leaf { close } Branch(Less) { close } }
}",
        "Less",
    );
}

fn assert_rename(source: &str, name: &str) {
    let error = parse(source).expect_err("authored declaration captures a built-in name");
    assert!(
        error.message.contains(&format!("`{name}` is reserved")),
        "{source}\n{error:?}"
    );
    assert!(
        error.message.contains("Rename this declaration"),
        "{error:?}"
    );
}

#[test]
fn built_in_references_and_constructor_headers_keep_their_exact_syntax() {
    let source = "spec builtin(x: Int, y: Int, result: Ordering) {
    compare(x, y) = Less
    show result = Greater
}
proof builtin {
    match result { Less { close } Equal { close } Greater { close } }
}";
    let document = parse(source).unwrap();
    assert!(document.has_ordering());
    assert!(
        document
            .authored()
            .iter()
            .all(|decl| !ordering::reserved(&decl.name))
    );
    let DeclKind::Theorem {
        params,
        requires,
        goal,
        ..
    } = &document.decls.last().unwrap().kind
    else {
        panic!("expected an ordinary spec")
    };
    assert_eq!(params[2].sort, "Ordering");
    assert_eq!(
        requires[0].1,
        Expr::Eq(
            Box::new(app("compare", vec![named("x"), named("y")])),
            Box::new(named("Less"))
        )
    );
    assert_eq!(
        *goal,
        Expr::Eq(Box::new(named("result")), Box::new(named("Greater")))
    );
}

#[test]
fn a_copied_solver_predicate_retains_the_raw_spelling_without_an_authored_collision() {
    let raw = json!([[
        "app",
        "compare",
        49167,
        "Bool",
        [["app", "1", 512, "Int", []]]
    ]]);
    let view = caffeine_discovery::snapshot::render(&raw.to_string()).unwrap();
    let document = parse(&view).unwrap();
    assert_eq!(document.snapshot.as_deref(), Some(view.as_str()));
    assert!(
        document
            .decls
            .iter()
            .all(|decl| !ordering::reserved(&decl.name))
    );
    assert_eq!(
        caffeine_discovery::snapshot::reopen(&view).unwrap(),
        "(declare-fun compare (Int) Bool)\n(assert (compare 1))\n"
    );
}
