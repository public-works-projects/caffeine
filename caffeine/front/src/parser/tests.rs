use caffeine_kernel::syntax::{DeclKind, Expr, Pos, Proof, ProofKind};

use super::parse;

const APPLICATIONS: &str = r#"// Signature.
sort L
function alpha(L) -> L
predicate P(L)
axiom reflexive(x: L) { P(x) }
theorem example(x: L) requires h: P(x), h2: P(alpha(x)) {
    show P(alpha(x))
    proof {
        have first = fact(alpha(x))(h)(lemma(x))
        exact first
    }
}"#;

#[test]
fn parses_declarations_and_preserves_proof_application_groups() {
    let decls = parse(APPLICATIONS).unwrap();
    assert_eq!(decls.len(), 5);
    assert!(matches!(&decls[0].kind, DeclKind::Sort));
    assert!(matches!(&decls[1].kind, DeclKind::Function(from, to) if from == &["L"] && to == "L"));
    assert!(
        matches!(&decls[2].kind, DeclKind::Function(from, to) if from == &["L"] && to == "Bool")
    );
    let DeclKind::Theorem {
        requires, proof, ..
    } = &decls[4].kind
    else {
        panic!("expected theorem")
    };
    assert_eq!(
        requires.iter().map(|p| p.0.as_str()).collect::<Vec<_>>(),
        ["h", "h2"]
    );
    let ProofKind::Block(bindings, conclusion) = &proof.kind else {
        panic!("expected proof block")
    };
    assert_eq!(bindings[0].0, "first");
    let ProofKind::Apply(head, groups) = &bindings[0].1.kind else {
        panic!("expected application")
    };
    assert_eq!(head, "fact");
    assert_eq!(groups.len(), 3);
    assert!(
        matches!(&groups[0][0].kind, ProofKind::Apply(name, argument) if name == "alpha" && argument.len() == 1)
    );
    assert!(
        matches!(&conclusion.kind, ProofKind::Apply(name, args) if name == "first" && args.is_empty())
    );
}

#[test]
fn handles_equation_boundaries_and_formula_precedence() {
    let decls = parse(
        r#"data E = Leaf | Node(E, E)
def holds(x: E) -> Bool {
    holds(Leaf) = false
    holds(Node(l,r)) = forall t: E. P(t) or Q(t) implies f(l) = f(r)
}"#,
    )
    .unwrap();
    let DeclKind::Data(constructors) = &decls[0].kind else {
        panic!("expected datatype")
    };
    assert!(constructors[0].fields.is_empty());
    assert_eq!(constructors[1].fields, ["E", "E"]);

    let DeclKind::Def(_, sort, equations) = &decls[1].kind else {
        panic!("expected definition")
    };
    assert_eq!(sort, "Bool");
    assert_eq!(equations.len(), 2);
    assert!(matches!(equations[0].rhs, Expr::False));
    assert_eq!(equations[1].pos, Pos { line: 4, column: 5 });

    let Expr::Forall(param, body) = &equations[1].rhs else {
        panic!("expected quantifier")
    };
    assert_eq!(param.name, "t");
    let Expr::Imp(premise, conclusion) = &**body else {
        panic!("expected implication")
    };
    assert!(matches!(**premise, Expr::Or(..)));
    assert!(matches!(**conclusion, Expr::Eq(..)));
}

const INDUCTION: &str = r#"theorem example(e: E) requires h: P(e) {
    show f(e) = g(e)
    proof {
        induction e generalizing h {
            Leaf => refl
            Node(l,r) with ihL, ihR => {
                have left = ihL(fun x hx => h(x)(orLeft(hx)))
                have right = ihR(fun x hx => h(x)(orRight(hx)))
                exact congr op(e, _, _)(left, right)
            }
        }
    }
}"#;

#[test]
fn preserves_induction_cases_and_their_proofs() {
    let decls = parse(INDUCTION).unwrap();
    let DeclKind::Theorem { proof, .. } = &decls[0].kind else {
        panic!("expected theorem")
    };
    let ProofKind::Induction {
        var,
        generalizing,
        cases,
    } = &proof.kind
    else {
        panic!("expected induction")
    };
    assert_eq!(var, "e");
    assert_eq!(generalizing, &["h"]);
    assert_eq!(cases[0].constructor, "Leaf");
    assert!(matches!(cases[0].proof.kind, ProofKind::Refl));
    let node = &cases[1];
    assert_eq!(
        node.pos,
        Pos {
            line: 6,
            column: 13
        }
    );
    assert_eq!(node.fields, ["l", "r"]);
    assert_eq!(node.hypotheses, ["ihL", "ihR"]);
    assert_node_proof(&node.proof);
}

fn assert_node_proof(proof: &Proof) {
    let ProofKind::Block(bindings, conclusion) = &proof.kind else {
        panic!("expected case block")
    };
    let ProofKind::Apply(_, groups) = &bindings[0].1.kind else {
        panic!("expected hypothesis application")
    };
    assert!(matches!(&groups[0][0].kind, ProofKind::Fun(binders, _) if binders == &["x", "hx"]));
    let ProofKind::Congr(head, slots, arguments) = &conclusion.kind else {
        panic!("expected congruence")
    };
    assert_eq!(head, "op");
    assert!(matches!(slots.as_slice(), [Some(Expr::Name(name)), None, None] if name == "e"));
    assert_eq!(arguments.len(), 2);
}

#[test]
fn leaves_missing_case_hypotheses_to_the_kernel() {
    let decls =
        parse("theorem t(e: E) { show f(e) = f(e) proof { induction e { Node(l,r) => refl } } }")
            .unwrap();
    let DeclKind::Theorem { proof, .. } = &decls[0].kind else {
        panic!("expected theorem")
    };
    let ProofKind::Induction { cases, .. } = &proof.kind else {
        panic!("expected induction")
    };
    assert!(cases[0].hypotheses.is_empty());
}

#[test]
fn reports_missing_delimiters_proofs_and_unexpected_input() {
    for (input, line, column, message) in [
        ("sort A\nfunction f(A -> A", 2, 14, "expected `,` or `)`"),
        ("axiom a(x: A) { P(x)\n", 2, 1, "expected `}`"),
        ("sort Θ // 🙂\r\nfunction f(Θ) => Θ", 2, 15, "expected `->`"),
        ("sort Θ ?", 1, 8, "unexpected character"),
        (
            "theorem t() { show P(x) proof {} }",
            1,
            32,
            "expected `exact`",
        ),
        ("axiom p() { x = y = z }", 1, 19, "chained equality"),
        ("sort sort", 1, 6, "expected a declaration name"),
        ("sort A stray", 1, 8, "expected a declaration"),
    ] {
        let error = parse(input).unwrap_err();
        assert_eq!(error.pos, Pos { line, column }, "{input:?}");
        assert!(
            error.message.contains(message),
            "{input:?}: {}",
            error.message
        );
    }
}

#[test]
fn reports_excessive_nesting() {
    let opens = "(".repeat(256);
    let closes = ")".repeat(256);
    let source = format!("axiom p() {{ {opens}P(x){closes} }}");
    assert!(
        parse(&source)
            .unwrap_err()
            .message
            .contains("source nesting")
    );
    let disjunctions = "P(x) or ".repeat(256);
    let source = format!("axiom p() {{ {disjunctions}P(x) }}");
    assert!(
        parse(&source)
            .unwrap_err()
            .message
            .contains("source nesting")
    );
}
