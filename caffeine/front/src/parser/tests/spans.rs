use super::parse;
use std::ops::Range;

fn span(source: &str, text: &str) -> Range<usize> {
    let start = source.find(text).unwrap();
    start..start + text.len()
}

#[test]
fn byte_offsets_keep_the_previous_state_inside_a_continued_line() {
    let source = "spec main(x: Int) { show x = x }
proof main {
    use h(
        x // λ
    ) // done
    arith bound: x = x by norm
    allow next
    use bound
    close
}
"
    .replace('\n', "\r\n");
    let doc = parse(&source).unwrap();
    let use_span = span(&source, "use h(\r\n        x // λ\r\n    )");
    let arith = span(&source, "arith bound: x = x by norm");
    let allowed = span(&source, "allow next");
    let close = span(&source, "close");
    assert_eq!(doc.step_span("main", &[], 0), Some(use_span.clone()));
    assert_eq!(doc.step_span("main", &[], 1), Some(arith.clone()));
    assert_eq!(
        doc.step_span("main", &[], 2),
        Some(span(&source, "use bound"))
    );
    assert_eq!(doc.step_span("main", &[], 3), None);
    assert_eq!(doc.arm_span("main", &[]), None);
    let lambda = source.find('λ').unwrap();
    for offset in [use_span.start, lambda, use_span.end - 1] {
        let point = doc.point_at(offset).unwrap();
        assert_eq!(point.theorem, "main");
        assert!(point.path.is_empty());
        assert_eq!(point.lines, 0);
        assert_eq!(point.span, use_span);
        assert!(!point.closed);
    }
    assert!(doc.point_at(lambda + 1).is_none());
    let after_use = doc.point_at(use_span.end).unwrap();
    assert_eq!(after_use.lines, 1);
    assert_eq!(after_use.span, use_span.end..use_span.end);
    assert_eq!(doc.point_at(arith.start + 4).unwrap().lines, 1);
    let before_allow = doc.point_at(allowed.start).unwrap();
    assert_eq!(before_allow.span, allowed);
    assert!(before_allow.allows.is_empty());
    let after_allow = doc.point_at(allowed.end).unwrap();
    assert_eq!(after_allow.lines, 2);
    assert_eq!(after_allow.allows, [("next".into(), allowed)]);
    let at_close = doc.point_at(close.start).unwrap();
    assert_eq!(at_close.lines, 3);
    assert_eq!(at_close.span, close);
    assert!(!at_close.closed);
    assert!(doc.point_at(close.end).unwrap().closed);
}

#[test]
fn constructor_arms_resolve_their_own_lines_and_inherit_only_outer_allows() {
    let source = "data N = Z | S(N)
proof recurse {
    allow shared
    induction n {
        Z {
            allow base
            close
        }
        S(k) with ih {
            use ih
        }
    }
}
spec recurse(n: N) {
    hyp: (
        n = n
    )
    spec local(x: N) { x = x }
    n = n
    show n = n
}
";
    let doc = parse(source).unwrap();
    let header = span(source, "S(k) with ih");
    let first_header = span(source, "Z {\n").start;
    let shared = ("shared".into(), span(source, "allow shared"));
    assert_eq!(doc.arm_span("recurse", &[1]), Some(header.clone()));
    assert_eq!(
        doc.arm_span("recurse", &[0]),
        Some(first_header..first_header + 1)
    );
    assert_eq!(doc.arm_span("recurse", &[1, 0]), None);
    assert_eq!(
        doc.step_span("recurse", &[1], 0),
        Some(span(source, "use ih"))
    );
    let here = doc.point_at(header.start).unwrap();
    assert_eq!(here.path, [1]);
    assert_eq!(here.lines, 0);
    assert_eq!(here.span, header);
    assert_eq!(here.allows.as_slice(), std::slice::from_ref(&shared));
    let first_brace = span(source, "}\n        S").start;
    let first = doc.point_at(first_brace).unwrap();
    assert_eq!(first.path, [0]);
    assert_eq!(
        first.allows,
        [shared, ("base".into(), span(source, "allow base"))]
    );
    assert!(first.closed);
    let second_brace = span(source, "}\n    }\n}").start;
    let second = doc.point_at(second_brace).unwrap();
    assert_eq!(second.path, [1]);
    assert_eq!(second.lines, 1);
    assert!(!second.closed);
    let root_brace = span(source, "}\nspec recurse").start;
    let root = doc.point_at(root_brace).unwrap();
    assert!(root.path.is_empty());
    assert_eq!(root.lines, 0);
    assert!(root.after_split);
    assert!(!root.closed);
    assert!(doc.point_at(root_brace + 1).is_none());
    assert_eq!(
        doc.premise_span("recurse", "hyp"),
        Some(span(source, "hyp: (\n        n = n\n    )"))
    );
    assert_eq!(
        doc.premise_span("recurse", "local"),
        Some(span(source, "spec local(x: N) { x = x }"))
    );
    let bare_premise = span(source, "n = n\n    show").start;
    assert_eq!(
        doc.premise_span("recurse", "$fact.2"),
        Some(bare_premise..bare_premise + "n = n".len())
    );
}

#[test]
fn inline_match_arm_ends_at_its_brace() {
    let source = "data N = Z | S(N)
spec t(n: N) { n = n }
proof t {
    match n {
        Z { close }
        S(k) { }
    }
}
";
    let doc = parse(source).unwrap();
    let brace = span(source, "}\n        S").start;
    let point = doc.point_at(brace).unwrap();
    assert_eq!(point.path, [0]);
    assert!(point.closed);
    let between = doc.point_at(brace + 1).unwrap();
    assert!(between.path.is_empty());
    assert!(!between.after_split);
    assert!(!between.closed);
    let header = span(source, "S(k)");
    assert_eq!(doc.arm_span("t", &[1]), Some(header.clone()));
    assert_eq!(doc.point_at(header.start + 1).unwrap().span, header);
}

#[test]
fn proof_offsets_follow_source_order_even_when_the_specs_do_not() {
    let source = "proof second { close }
spec first { false }
spec second { false }
proof first { }
";
    let doc = parse(source).unwrap();
    let first = span(source, "proof first").start;
    let second = span(source, "proof second").start;
    assert_eq!(doc.point_at(first).unwrap().theorem, "first");
    assert_eq!(doc.point_at(second).unwrap().theorem, "second");
    assert!(doc.point_at(span(source, "spec first").start).is_none());
    assert_eq!(doc.premise_span("first", "$fact.0"), None);
    assert!(doc.point_at(source.len() + 1).is_none());
}

#[test]
fn use_site_retains_the_written_constructor_arguments_after_elaboration() {
    use caffeine_kernel::syntax::{DeclKind, ProofKind};

    let source = "data Tree = Leaf | Node(Tree, Tree)
def keep(t: Tree, a: Tree) -> Tree {
    keep(Leaf, a) = a
    keep(Node(l, r), a) = Node(l, r)
}
spec demo(α: Tree, β: Tree) { α = α }
proof demo {
    use keep(
        Node(α, // inside an argument
             β), // outside that argument
        (if α = β then α else β)
    )
    close
}"
    .replace('\n', "\r\n");
    let doc = parse(&source).unwrap();
    let definition_use = doc.step_span("demo", &[], 0).unwrap();
    let (head, args) = doc.use_site(definition_use.start).unwrap();
    assert_eq!(head, "keep");
    assert_eq!(
        args,
        [
            span(&source, "Node(α, // inside an argument\r\n             β)"),
            span(&source, "(if α = β then α else β)")
        ]
    );
    assert!(doc.use_site(definition_use.start + 1).is_none());

    let decl = doc.decls.iter().find(|decl| decl.name == "demo").unwrap();
    let DeclKind::Theorem { proof, .. } = &decl.kind else {
        panic!("expected theorem");
    };
    let ProofKind::Close { lines, .. } = &proof.kind else {
        panic!("expected linear proof");
    };
    let elaborated = lines[0].as_use().unwrap();
    assert_eq!(elaborated.name, "keep_Node");
    assert_eq!(elaborated.args.len(), 3);
}

#[test]
fn use_sites_in_an_arm_distinguish_arguments_witnesses_and_steps_without_uses() {
    let source = "spec demo(x: Int) { x = x }
proof demo {
    if x = x {
        use é(x + 2) with λ, μ
        use choose with z
        use empty()
        arith same: x = x by norm
        close
    } else { close }
}";
    let doc = parse(source).unwrap();
    let expected: [(&str, Vec<Range<usize>>); 3] = [
        ("é", vec![span(source, "x + 2")]),
        ("choose", vec![]),
        ("empty", vec![]),
    ];
    for (index, (head, args)) in expected.iter().enumerate() {
        let start = doc.step_span("demo", &[0], index).unwrap().start;
        assert_eq!(doc.use_site(start), Some((*head, args.as_slice())));
    }
    let arithmetic = doc.step_span("demo", &[0], 3).unwrap().start;
    assert!(doc.use_site(arithmetic).is_none());
    assert!(doc.use_site(span(source, "with λ, μ").start).is_none());
}

#[test]
fn a_comma_group_offers_every_name_at_the_same_point() {
    let source = "spec main { true }\nproof main {\n    allow first, second\n    .\n    close\n}";
    let doc = parse(source).unwrap();
    let group = span(source, "allow first, second");
    assert!(doc.point_at(group.end - 1).unwrap().allows.is_empty());
    assert_eq!(
        doc.point_at(group.end).unwrap().allows,
        [("first".into(), group.clone()), ("second".into(), group)]
    );
    assert!(
        doc.point_at(source.find("close").unwrap())
            .unwrap()
            .allows
            .is_empty()
    );
    for bad in ["first,", "first, second[Bool]", "first second"] {
        assert!(parse(&source.replace("first, second", bad)).is_err());
    }
}
