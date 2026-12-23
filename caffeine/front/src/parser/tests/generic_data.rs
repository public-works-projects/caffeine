use super::{app, named, parse};
use crate::parser::Document;
use caffeine_kernel::syntax::{Decl, DeclKind, Expr, ProofKind};

const DATA: &str = "data List[A] = Nil | Cons(A, List[A])\ndata Tree = Node(List[Tree])\n";

fn declaration<'a>(doc: &'a Document, name: &str) -> &'a Decl {
    doc.decls.iter().find(|decl| decl.name == name).unwrap()
}

#[test]
fn datatype_declarations_and_terms_preserve_exact_ranks() {
    let text = format!(
        "{DATA}spec example[A](a: A) {{ Cons[A](a, Nil[A]) = Cons[A](a, Nil[A]) }}\n\
        todo example\nconstant nested: List[ List[Tree] ]\n"
    );
    let doc = parse(&text).unwrap();
    let list = declaration(&doc, "List");
    assert_eq!(list.sort_params, ["A"]);
    let DeclKind::Data(ctors) = &list.kind else {
        panic!("expected List scheme")
    };
    assert_eq!(ctors[0].name, "Nil");
    assert!(ctors[0].fields.is_empty());
    assert_eq!(ctors[1].fields, ["A", "List[A]"]);
    let DeclKind::Data(ctors) = &declaration(&doc, "Tree").kind else {
        panic!("expected Tree")
    };
    assert_eq!(ctors[0].fields, ["List[Tree]"]);
    let DeclKind::Theorem { goal, .. } = &declaration(&doc, "example").kind else {
        panic!("expected spec")
    };
    let cons = app("Cons[A]", vec![named("a"), named("Nil[A]")]);
    assert_eq!(*goal, Expr::Eq(Box::new(cons.clone()), Box::new(cons)));
    assert_eq!(
        declaration(&doc, "nested").kind,
        DeclKind::Function(vec![], "List[List[Tree]]".into())
    );
}

#[test]
fn bare_arm_labels_use_specialized_fields_and_keep_implicit_ih_names_fresh() {
    let doc = parse(&format!(
        "{DATA}spec same[ih1](xs: List[ih1]) {{ xs = xs }}
proof same {{
    induction xs {{
        Nil {{ close }}
        Cons(x, rest) {{
            use ih2
            close
        }}
    }}
}}
spec inspect(xs: List[Tree]) {{ xs = xs }}
proof inspect {{
    match xs {{
        Nil {{ close }}
        Cons(x, rest) {{ close }}
    }}
}}
"
    ))
    .unwrap();
    for (name, induction) in [("same", true), ("inspect", false)] {
        let DeclKind::Theorem { proof, .. } = &declaration(&doc, name).kind else {
            panic!("expected proved spec")
        };
        let cases = match (&proof.kind, induction) {
            (ProofKind::Induction { cases, .. }, true)
            | (ProofKind::Match { cases, .. }, false) => cases,
            _ => panic!("unexpected split type"),
        };
        assert_eq!(cases[0].constructor, "Nil");
        assert!(cases[0].hypotheses.is_empty());
        assert_eq!(cases[1].constructor, "Cons");
        assert_eq!(cases[1].fields, ["x", "rest"]);
        assert_eq!(
            cases[1].hypotheses,
            if induction { &["ih2"][..] } else { &[] }
        );
    }
}

#[test]
fn generic_datatypes_do_not_declare_unsaturated_conditional_ranks() {
    let doc = parse(&format!(
        "{DATA}spec choose[A](xs: List[A]) {{ (if true then xs else xs) = xs }}\ntodo choose"
    ))
    .unwrap();
    assert!(doc.decls.iter().any(|decl| decl.name == "$ite.Tree"));
    assert!(!doc.decls.iter().any(|decl| decl.name == "$ite.List"));
}

const EXPLICIT: &str = "function keep(List[Int]) -> List[Int]
spec keep_Nil { keep(Nil[Int]) = Nil[Int] }
spec keep_Cons(a: Int, rest: List[Int]) { keep(Cons[Int](a, rest)) = Cons[Int](a, rest) }
defined keep by keep_Nil, keep_Cons
";

const SHORTHAND: &str = "def keep(xs: List[Int]) -> List[Int] {
    keep(Nil[Int]) = Nil[Int]
    keep(Cons[Int](a, rest)) = Cons[Int](a, rest)
}
";

#[test]
fn specialized_definition_uses_select_bare_labels_and_pass_exact_fields() {
    for definition in [EXPLICIT, SHORTHAND] {
        let source = format!("{DATA}{definition}spec test(t: List[Int]) {{ keep(Cons[Int](1, t)) = Cons[Int](1, t) }}
proof test {{
    use keep(Nil[ Int ])
    use keep(Cons[ Int ](1, t))
    close
}}
");
        let doc = parse(&source).unwrap();
        let DeclKind::Theorem { proof, .. } = &declaration(&doc, "test").kind else {
            panic!("expected proved spec")
        };
        let ProofKind::Close { lines, .. } = &proof.kind else {
            panic!("expected direct proof")
        };
        let empty = lines[0].as_use().unwrap();
        assert_eq!(empty.name, "keep_Nil");
        assert!(empty.args.is_empty());
        let cons = lines[1].as_use().unwrap();
        assert_eq!(cons.name, "keep_Cons");
        assert_eq!(cons.args, [named("$int.1"), named("t")]);
        let (head, args) = doc.use_site(source.find("use keep(Cons").unwrap()).unwrap();
        assert_eq!(head, "keep");
        assert_eq!(&source[args[0].clone()], "Cons[ Int ](1, t)");
    }
}

#[test]
fn different_actuals_cannot_select_specialized_definition_clauses() {
    let authored = format!(
        "{DATA}{SHORTHAND}spec wrong {{ true }}\nproof wrong {{\n    use keep(Nil[Bool])\n    close\n}}"
    );
    assert!(
        parse(&authored)
            .unwrap_err()
            .message
            .contains("No matching equation")
    );
    let authored = format!(
        "{DATA}{}",
        EXPLICIT.replace("keep(Nil[Int])", "keep(Nil[Bool])")
    );
    assert!(
        parse(&authored)
            .unwrap_err()
            .message
            .contains("exact argument sort")
    );
    let authored = format!("{DATA}{}", EXPLICIT.replace("a: Int", "a: Bool"));
    assert!(
        parse(&authored)
            .unwrap_err()
            .message
            .contains("pattern names and sorts in order")
    );
}

#[test]
fn explicit_sort_args_belong_to_terms_and_datatype_headers() {
    for source in [
        "data List[] = Nil",
        "data List[A,A] = Nil",
        "data List[A] = Nil[A]",
        "data List[A] = Cons(A, List[])",
        "def f[A](x: List[A]) -> List[A] { f(x) = x }",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
    for split in ["induction", "match"] {
        let source = format!(
            "{DATA}spec t(xs: List[Int]) {{ true }}\nproof t {{ {split} xs {{ Nil[Int] {{ close }} }} }}"
        );
        assert!(
            parse(&source)
                .unwrap_err()
                .message
                .contains("bare constructor")
        );
    }
}
