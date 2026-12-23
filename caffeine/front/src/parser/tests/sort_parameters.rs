use super::{app, named, parse};
use crate::parser::{Document, LexemeKind, tokenize};
use caffeine_kernel::syntax::{Applied, Decl, DeclKind, Expr, ProofKind};

fn decl<'a>(doc: &'a Document, name: &str) -> &'a Decl {
    doc.decls.iter().find(|decl| decl.name == name).unwrap()
}

#[test]
fn declarations_keep_formal_order_and_canonical_term_keys() {
    let doc = parse(
        "function f[A, B](A) -> B\nconstant seed[A]: A\npredicate P[A](A)\n\
        spec id[A](x: A) {\n    show f[ A, A ](x) = seed[A]\n    trigger f[A, A](x)\n}\n\
        postulate id\n",
    )
    .unwrap();
    for (name, formals, rank) in [
        (
            "f",
            vec!["A", "B"],
            DeclKind::Function(vec!["A".into()], "B".into()),
        ),
        ("seed", vec!["A"], DeclKind::Function(vec![], "A".into())),
        (
            "P",
            vec!["A"],
            DeclKind::Function(vec!["A".into()], "Bool".into()),
        ),
    ] {
        let symbol = decl(&doc, name);
        assert_eq!(symbol.sort_params, formals);
        assert_eq!(symbol.kind, rank);
    }
    let spec = decl(&doc, "id");
    assert_eq!(spec.sort_params, ["A"]);
    let DeclKind::Axiom(params, statement) = &spec.kind else {
        panic!("postulated spec")
    };
    assert_eq!(params[0].sort, "A");
    let instance = app("f[A,A]", vec![named("x")]);
    assert_eq!(doc.triggers["id"], [vec![instance.clone()]]);
    assert_eq!(
        statement,
        &Expr::Eq(Box::new(instance), Box::new(named("seed[A]")))
    );
}

#[test]
fn proof_inherits_formals_and_uses_the_scheme_for_ordering() {
    let source = "constant seed[A]: A
proof earlier {
    allow later
    use later[ α ](seed[ α ])
    close
}
spec earlier[α] { true }
spec later[A](x: A) { x = x }
proof later { close }
";
    let doc = parse(source).unwrap();
    let names: Vec<_> = doc.decls.iter().map(|decl| decl.name.as_str()).collect();
    assert_eq!(names, ["seed", "later", "earlier"]);
    let earlier = decl(&doc, "earlier");
    assert_eq!(earlier.sort_params, ["α"]);
    let DeclKind::Theorem { proof, .. } = &earlier.kind else {
        panic!("proved spec")
    };
    let ProofKind::Close { lines, .. } = &proof.kind else {
        panic!("direct proof")
    };
    let item = lines[0].as_use().unwrap();
    assert_eq!(item.name, "later[α]");
    assert_eq!(item.args, [named("seed[α]")]);
    let (head, args) = doc.use_site(source.find("use later").unwrap()).unwrap();
    assert_eq!(head, "later[α]");
    assert_eq!(&source[args[0].clone()], "seed[ α ]");
    assert_eq!(doc.slots[0].allows.iter().next().unwrap().1, "later");
}

#[test]
fn rigid_tuples_keep_the_entire_recursive_component_together() {
    let doc = parse(
        "spec f[A] { true }\nspec g[B] { true }\n\
        proof f {\n    use g[A]\n    close\n}\n\
        proof g {\n    use f[B]\n    close\n}\n",
    )
    .unwrap();
    let proofs: Vec<_> = doc.decls.iter().collect();
    let groups = crate::elaborate::groups(&proofs);
    assert_eq!(groups.len(), 1);
    assert_eq!(groups[0].len(), 2);
}

#[test]
fn int_actual_is_registered_even_without_a_value_or_annotation() {
    let doc = parse(
        "spec seed[A] { true }\npostulate seed\n\
        spec instantiate { true }\nproof instantiate {\n    use seed[Int]\n    close\n}\n",
    )
    .unwrap();
    assert_eq!(doc.synthetic_decls, 1);
    assert_eq!(decl(&doc, "Int").kind, DeclKind::Sort);
}

#[test]
fn nested_sort_syntax_has_a_shared_depth_bound() {
    let doc = parse("constant s[A]: Pair[\n A, // first component\nList[Bool]\n]\n").unwrap();
    assert_eq!(
        decl(&doc, "s").kind,
        DeclKind::Function(vec![], "Pair[A,List[Bool]]".into())
    );
    let nested = |depth: usize| {
        format!(
            "constant s[A]: {}A{}\n",
            "F[".repeat(depth),
            "]".repeat(depth)
        )
    };
    assert!(parse(&nested(Applied::MAX_DEPTH)).is_ok());
    let error = parse(&nested(Applied::MAX_DEPTH + 1)).unwrap_err();
    assert!(error.message.contains("nested tuples"));
    let symbols: Vec<_> = tokenize("seed[ Int ]")
        .into_iter()
        .filter(|token| token.kind == LexemeKind::Symbol)
        .map(|token| token.text)
        .collect();
    assert_eq!(symbols, ["[", "]"]);
}

#[test]
fn malformed_or_unsupported_binders_fail_closed() {
    for source in [
        "function f[](A) -> A",
        "function f[A,](A) -> A",
        "function f[A,A](A) -> A",
        "function f[Bool](Bool) -> Bool",
        "function f[Int](Int) -> Int",
        "function f[A[B]](A) -> A",
        "function f[A(A) -> A",
        "sort T[A]",
        "data T[A] = C",
        "def id[A](x: A) -> A { id(x) = x }",
        "sort A\ndef id(x: A) -> A { id[A](x) = x }",
        "spec t[A] { true }\nproof t[A] { close }",
        "spec t { true }\nproof t {\n use t[]\n close\n}",
        "spec t { true }\nproof t {\n use t[Bool][Bool]\n close\n}",
        "spec t { true }\nproof t {\n allow t[Bool]\n close\n}",
        "spec t {\n spec h[A](x: A) { true }\n show true\n}\ntodo t",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
}

#[test]
fn defined_cannot_consume_a_scheme() {
    let prefix = "sort A\nfunction f(A) -> A\n";
    let body = "spec f_eq[B](x: A) { f(x) = x }\ndefined f by f_eq";
    let error = parse(&format!("{prefix}{body}")).unwrap_err();
    assert!(error.message.contains("cannot bind sort parameters"));
    let error = parse("function f[A](A) -> A\nspec f_eq { true }\ndefined f by f_eq").unwrap_err();
    assert!(
        error
            .message
            .contains("requires a function without sort parameters")
    );
    for ending in ["defined f[A] by f_eq", "defined f by f_eq[A]"] {
        assert!(parse(&format!("{prefix}spec f_eq(x: A) {{ f(x) = x }}\n{ending}")).is_err());
    }
}
