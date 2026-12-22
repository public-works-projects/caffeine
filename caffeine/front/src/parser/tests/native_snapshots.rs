use super::{app, named, parse};
use caffeine_kernel::{
    close_cases,
    syntax::{DeclKind, Expr},
};

const NATIVE_TREE: &str = "data Tree = Leaf | Node(child: Tree)
function child(Tree) -> Tree
predicate __z3_test_4e6f6465(Tree)
constant t: Tree
theorem {
    __z3_test_4e6f6465(t)
    child(t) = Leaf
    show false
}
";

#[test]
fn copied_native_datatype_keeps_lossless_text_and_ordinary_constructor_ranks() {
    let document = parse(NATIVE_TREE).unwrap();
    let lossless = document.snapshot.as_deref().unwrap();
    assert_eq!(lossless, NATIVE_TREE);
    let DeclKind::Data(constructors) = &document.decls[0].kind else {
        panic!("expected a datatype");
    };
    assert_eq!(constructors[1].fields, ["Tree"]);
    let script = caffeine_discovery::snapshot::reopen(lossless).unwrap();
    assert!(script.contains("declare-datatypes"), "{script}");
    assert!(script.contains("((_ is Node) t)"), "{script}");
    assert!(script.contains("(child t)"), "{script}");
    let theorem = document.decls.last().unwrap();
    assert!(
        close_cases(&document.decls, &theorem.name).unwrap()[0]
            .open
            .is_some()
    );
}

#[test]
fn copied_quantifier_can_shadow_a_constructor_name() {
    let source = NATIVE_TREE.replace(
        "    show false",
        "    (forall Leaf: Tree. child(Leaf) = Leaf)\n    show false",
    );
    let document = parse(&source).unwrap();
    assert_eq!(document.snapshot.as_deref(), Some(source.as_str()));
    let theorem = document.decls.last().unwrap();
    let DeclKind::Theorem { requires, .. } = &theorem.kind else {
        unreachable!()
    };
    let Expr::Forall(binder, body) = &requires[2].1 else {
        unreachable!()
    };
    assert_ne!(binder.name, "Leaf");
    assert_eq!(
        **body,
        Expr::Eq(
            Box::new(app("child", vec![named(&binder.name)])),
            Box::new(named(&binder.name))
        )
    );
    assert!(
        close_cases(&document.decls, &theorem.name).unwrap()[0]
            .open
            .is_some()
    );
}

#[test]
fn ordinary_source_cannot_declare_snapshot_selector_labels() {
    for source in [
        "data Tree = Leaf | Node(child: Tree)".into(),
        NATIVE_TREE.replace("theorem {", "theorem ordinary {"),
        NATIVE_TREE.replace("    show false", "    show false\n    close"),
    ] {
        assert!(parse(&source).is_err(), "{source}");
    }
    assert!(parse("data Tree = Leaf | Node(Tree)").is_ok());
}
