use super::{insert, parse};
use caffeine_kernel::syntax::{DeclKind, Expr, ProofKind, ProofLine};

mod arithmetic;
mod checkpoints;
mod copies;
mod defined;
mod euclidean;
mod forms;
mod generic_data;
mod guarded;
mod matching;
mod native_snapshots;
mod numeric_measures;
mod ordered_cases;
mod ordering_reservation;
mod real;
mod real_division;
mod real_snapshots;
mod redesign;
mod sort_parameters;
mod spans;
mod split_close;

fn named(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn app(name: &str, args: Vec<Expr>) -> Expr {
    Expr::App(name.into(), args)
}

#[test]
fn local_specs_and_instances_keep_names_and_trigger_groups() {
    let source = "
sort A
function f(A) -> A
predicate P(A)
spec step(x: A) {
    P(x) implies P(f(x))
    trigger P(x), f(x)
    trigger P(f(x))
}
postulate step
spec twice(a: A) {
    h: P(a)
    spec local(b: A) {
        P(b)
        trigger P(b)
    }
    show P(f(f(a)))
}
proof twice {
    use step(a)
    use step(f(a))
    close
}
";
    let document = parse(source).unwrap();
    assert_eq!(
        document.triggers["step"][0],
        [app("P", vec![named("x")]), app("f", vec![named("x")])]
    );
    assert_eq!(document.triggers["step"].len(), 2);
    assert_eq!(document.triggers["twice/local"].len(), 1);
    let DeclKind::Theorem {
        requires, proof, ..
    } = &document.decls[4].kind
    else {
        panic!("expected the theorem");
    };
    assert_eq!(requires[0].0, "h");
    assert_eq!(requires[1].0, "local");
    let ProofKind::Close {
        complete: true,
        lines,
    } = &proof.kind
    else {
        panic!("expected a complete proof");
    };
    let [ProofLine::Use(_), ProofLine::Use(second)] = lines.as_slice() else {
        panic!("expected two uses");
    };
    assert_eq!(second.args, [app("f", vec![named("a")])]);
}

#[test]
fn named_spec_preserves_each_clause_and_quantifier_annotation() {
    let source = "
sort A
predicate P(A)
constant x!0: A
spec facts {
    h: (forall x: A @qid(#22) @skid(k) @weight(3) @trigger(P(x)). P(x)) or P(x!0)
    (forall x: A. P(x)) or not P(x!0)
    show false
}
todo facts
";
    let document = parse(source).unwrap();
    assert!(document.slots.is_empty());
    let annotations = &document.annotations[0];
    assert_eq!(annotations.qid.as_deref(), Some("#22"));
    assert_eq!(annotations.skid.as_deref(), Some("k"));
    assert_eq!(annotations.weight, Some(3));
    assert_eq!(annotations.triggers, [vec![app("P", vec![named("x")])]]);
    let DeclKind::Theorem { requires, goal, .. } = &document.decls[3].kind else {
        panic!("expected a named spec");
    };
    assert_eq!(*goal, Expr::False);
    assert_eq!(requires[0].0, "h");
    assert!(requires[1].0.starts_with("$fact."));
    for (_, body) in requires {
        assert!(matches!(body, Expr::Or(guard, _) if matches!(**guard, Expr::Forall(..))));
    }
}

#[test]
fn indentation_and_parentheses_continue_expressions() {
    let document = parse(
        "
spec check {
    constant a: Bool
    not a =
        false
    show (
a =
a
    )
}
proof check { close }
",
    )
    .unwrap();
    let DeclKind::Theorem {
        params, requires, ..
    } = &document.decls[0].kind
    else {
        panic!("expected a theorem");
    };
    assert_eq!(params[0].name, "a");
    assert!(matches!(&requires[0].1, Expr::Imp(lhs, rhs)
        if matches!(**lhs, Expr::Eq(..)) && **rhs == Expr::False));
    assert!(parse("spec b {\n    show a =\n    a\n}\ntodo b\n").is_err());
    assert!(parse("spec t { show a = b = c }\ntodo t").is_err());
}

#[test]
fn induction_scopes_arm_proofs_and_edits() {
    let source = "
data Nat = Z | S(Nat)
spec check(n: Nat, q: Bool) {
    h: n = n
    j: q
    show n = n
}
proof check {
    induction n {
        Z {
            close
        }
        S(k) with ih {
            use ih with w
        }
    }
}
";
    let document = parse(source).unwrap();
    let DeclKind::Theorem { proof, .. } = &document.decls[1].kind else {
        panic!("expected a theorem");
    };
    let ProofKind::Induction { cases, .. } = &proof.kind else {
        panic!("expected induction");
    };
    assert_eq!(cases[1].hypotheses, ["ih"]);
    let ProofKind::Close {
        lines,
        complete: false,
    } = &cases[1].proof.kind
    else {
        panic!("expected an open arm");
    };
    assert_eq!(lines[0].as_use().unwrap().witnesses, ["w"]);
    assert!(document.slots[0].complete);
    let edited = insert(source, &document.slots[1], &["use h(w)".into()]);
    assert!(edited.contains("use ih with w\n            use h(w)\n            close\n        }"));
    assert!(parse(&edited).unwrap().slots[1].complete);

    let implicit = parse(&source.replace(" with ih", "")).unwrap();
    let DeclKind::Theorem { proof, .. } = &implicit.decls[1].kind else {
        unreachable!()
    };
    let ProofKind::Induction { cases, .. } = &proof.kind else {
        unreachable!()
    };
    assert_eq!(cases[1].hypotheses, ["ih1"]);
}

#[test]
fn edits_preserve_line_endings_indentation_and_comments() {
    let source = "spec t { show true }\r\nproof t {\r\n\t// Preserve 🙂\r\n\tclose // close comment\r\n}\r\n";
    let parsed = parse(source).unwrap();
    let slot = &parsed.slots[0];
    assert_eq!(&source[slot.body_start..slot.body_end], "close");
    let updated = insert(source, slot, &["use x".into()]);
    assert_eq!(updated, source.replace("\tclose", "\tuse x\r\n\tclose"));
    assert_eq!(insert(source, slot, &["use x\n}\n".into()]), source);
    let inline = "spec t { show true }\nproof t { }\n";
    let slot = &parse(inline).unwrap().slots[0];
    let updated = insert(inline, slot, &[]);
    assert!(updated.contains("\n    close\n}"));
    assert!(parse(&updated).unwrap().slots[0].complete);
}

#[test]
fn display_operators_produce_scoped_ranks() {
    let source = "
sort A
constant a: A
constant b: A
spec t {
    show (if -007 + 0 <= 2 then a else b) = a
}
todo t
";
    let document = parse(source).unwrap();
    let names: Vec<_> = document
        .decls
        .iter()
        .map(|decl| decl.name.as_str())
        .collect();
    assert!(names.contains(&"$int.-7"));
    assert!(names.contains(&"$int.add"));
    assert!(names.contains(&"$int.le"));
    assert!(names.contains(&"$ite.A"));
    let DeclKind::Theorem { goal, .. } = &document.decls.last().unwrap().kind else {
        unreachable!()
    };
    assert!(
        matches!(goal, Expr::Eq(left, _) if matches!(&**left, Expr::App(head, _) if head == "$ite"))
    );
}

#[test]
fn malformed_proofs_and_trailing_source_fail_closed() {
    for text in [
        "sort\nA",
        "data A = Int",
        "spec t {\n  show if true\nthen true\nelse false\n}\nproof t { close }",
        "spec t { show false }\nproof t {\n  use\n  step\n  close\n}",
        "spec t { show false }\nproof t {\n  use step with Int\n  close\n}",
        "spec t { show false use }\nproof t {}",
        "spec t { show false }\nproof t { induction n {} }",
        "show false\nsort A\n",
        "spec r(x: A) {\n   P(x)\n   trigger\n}\npostulate r",
        "spec r() {\n   false if true\n   , false\n}\npostulate r",
        "spec t { show false }\nproof t {\n   use h with x\n   , y\n   close\n}",
        "spec t {\n  unless true { }\n  show false\n}\ntodo t",
        "spec t {\n   show forall x: A @qid(q) @qid(r). false\n}\ntodo t",
    ] {
        assert!(parse(text).is_err(), "{text}");
    }
}

#[test]
fn keeps_explicit_empty_trigger_groups() {
    let parsed =
        parse("spec r() {\n    false\n    trigger ()\n}\npostulate r\nspec t { show forall b: Bool @trigger(). b }\ntodo t\n")
            .unwrap();
    assert_eq!(parsed.triggers["r"], [Vec::<Expr>::new()]);
    assert_eq!(parsed.annotations[1].triggers, [Vec::<Expr>::new()]);
}

#[test]
fn kernel_statement_reads_back_with_global_names_ints_and_conditionals() {
    let prefix = "sort A\nconstant v0: A\n";
    let goal = "(if true then x else y) = x and (1 + 2) = (1 + 2)";
    let input = format!("{prefix}spec t(x: A, y: A) {{ show {goal} }}\nproof t {{ close }}");
    let document = parse(&input).unwrap();
    let statement = &caffeine_kernel::check(&document.decls, Some("t")).unwrap()[0].statement;
    assert!(!statement.contains("forall v0:"));
    assert!(statement.contains("if ") && statement.contains("(1 + 2)"));
    let source = format!(
        "{prefix}spec copy() {{\n    {statement}\n}}\npostulate copy\n\
        spec echo(x: A, y: A) {{ show {goal} }}\nproof echo {{\n    use copy(x, y)\n    close\n}}"
    );
    let document = parse(&source).unwrap();
    let report = &caffeine_kernel::check(&document.decls, Some("echo")).unwrap()[0];
    assert_eq!(&report.statement, statement);
    assert_eq!(report.dependencies, [format!("axiom copy : {statement}")]);
}
