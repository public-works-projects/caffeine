use std::{collections::HashSet, ops::Range};

use caffeine_kernel::syntax::{Case, Decl, DeclKind, Error, Pos, Proof, ProofKind};

use crate::{
    lexer::{Kind, lex},
    parser,
};

const SOURCE_START: Pos = Pos { line: 1, column: 1 };

struct Edit {
    span: Range<usize>,
    text: String,
}

/// Replaces selected automatic proofs with explicit proof expressions.
///
/// A target of `None` selects the entire theorem proof. A named target selects
/// one case of the theorem's outermost induction. Other text stays byte-for-byte
/// identical. The kernel must still replay the returned source.
pub fn fill(
    source: &str,
    decls: &[Decl],
    theorem: &str,
    replacements: &[(Option<String>, String)],
) -> Result<String, Error> {
    let mut expected = current_declarations(source, decls)?;
    let theorem = declaration_index(&expected, theorem)?;
    let DeclKind::Theorem { proof, .. } = &mut expected[theorem].kind else {
        return Err(expected[theorem].pos.error("expected a theorem"));
    };
    let pos = proof.pos;
    let mut edits = Vec::with_capacity(replacements.len());
    let mut seen = HashSet::new();

    for (case, replacement) in replacements {
        if !seen.insert(case.as_deref()) {
            return Err(pos.error("more than one replacement for the same proof slot"));
        }
        let target = match case {
            Some(name) => case_proof(proof, name)?,
            None => &mut *proof,
        };
        let (span, _) = auto_slot(target)?;
        let (new, spelling) = parser::proof_expression(replacement).map_err(|error| {
            target.pos.error(format!(
                "invalid replacement proof at {}:{} ({})",
                error.pos.line, error.pos.column, error.message
            ))
        })?;
        let text = if case.is_some() {
            *target = new;
            format!("exact {spelling}")
        } else {
            target.kind = ProofKind::Block(Vec::new(), Box::new(new));
            format!("proof {{ exact {spelling} }}")
        };
        edits.push(Edit { span, text });
    }

    apply_and_reparse(source, expected, edits, pos)
}

/// Replaces an unhinted theorem hole with structural induction case holes.
///
/// Field and induction-hypothesis names are fresh throughout the input. Each
/// theorem hypothesis is generalized. The generated scaffold requires kernel
/// validation before any case can be searched.
pub fn scaffold(source: &str, decls: &[Decl], theorem: &str, var: &str) -> Result<String, Error> {
    let mut expected = current_declarations(source, decls)?;
    let theorem = declaration_index(&expected, theorem)?;
    let declaration = &expected[theorem];
    let DeclKind::Theorem {
        params,
        requires,
        proof,
        ..
    } = &declaration.kind
    else {
        return Err(declaration.pos.error("expected a theorem"));
    };
    let (span, hinted) = auto_slot(proof)?;
    let pos = proof.pos;
    if hinted {
        return Err(pos.error("automatic induction requires an unhinted theorem hole"));
    }

    let parameter = params
        .iter()
        .find(|parameter| parameter.name == var)
        .ok_or_else(|| pos.error(format!("`{var}` is not a theorem parameter")))?;
    let sort = &parameter.sort;
    let data = expected[..theorem]
        .iter()
        .find(|decl| decl.name == *sort && matches!(decl.kind, DeclKind::Data(_)));
    let Some(Decl {
        kind: DeclKind::Data(constructors),
        ..
    }) = data
    else {
        return Err(pos.error(format!("`{sort}` is not a declared datatype")));
    };

    let generalizing: Vec<_> = requires.iter().map(|(name, _)| name.clone()).collect();
    let mut reserved: HashSet<_> = lex(source)
        .map_err(|_| pos.error("failed to read names in the checked source"))?
        .into_iter()
        .filter_map(|token| match token.kind {
            Kind::Word(word) => Some(word.to_owned()),
            _ => None,
        })
        .collect();
    let mut next_field = 1;
    let mut next_hypothesis = 1;
    let mut cases = Vec::with_capacity(constructors.len());
    let mut text = format!("proof {{\n        induction {var}");
    if !generalizing.is_empty() {
        text.push_str(" generalizing ");
        text.push_str(&generalizing.join(", "));
    }
    text.push_str(" {\n");
    for constructor in constructors {
        let mut fields = Vec::new();
        let mut hypotheses = Vec::new();
        for field_sort in &constructor.fields {
            fields.push(fresh_name(&mut reserved, "field", &mut next_field));
            if field_sort == sort {
                hypotheses.push(fresh_name(&mut reserved, "ih", &mut next_hypothesis));
            }
        }
        text.push_str("            ");
        text.push_str(&constructor.name);
        if !fields.is_empty() {
            text.push('(');
            text.push_str(&fields.join(", "));
            text.push(')');
        }
        if !hypotheses.is_empty() {
            text.push_str(" with ");
            text.push_str(&hypotheses.join(", "));
        }
        text.push_str(" => auto\n");
        cases.push(Case {
            pos,
            constructor: constructor.name.clone(),
            fields,
            hypotheses,
            proof: Proof {
                pos,
                kind: ProofKind::Auto {
                    start: 0,
                    end: 0,
                    hints: Vec::new(),
                },
            },
        });
    }
    text.push_str("        }\n    }");
    let DeclKind::Theorem { proof, .. } = &mut expected[theorem].kind else {
        unreachable!("the declaration was checked as a theorem")
    };
    proof.kind = ProofKind::Induction {
        var: var.to_owned(),
        generalizing,
        cases,
    };

    apply_and_reparse(source, expected, vec![Edit { span, text }], pos)
}

fn current_declarations(source: &str, decls: &[Decl]) -> Result<Vec<Decl>, Error> {
    let current = parser::parse(source)?;
    if current != decls {
        return Err(SOURCE_START.error("the parsed declarations no longer match the source"));
    }
    Ok(current)
}

fn declaration_index(declarations: &[Decl], name: &str) -> Result<usize, Error> {
    let mut matches = declarations
        .iter()
        .enumerate()
        .filter(|(_, decl)| decl.name == name);
    let (index, declaration) = matches
        .next()
        .ok_or_else(|| SOURCE_START.error(format!("unknown theorem `{name}`")))?;
    if matches.next().is_some() {
        return Err(declaration
            .pos
            .error(format!("ambiguous theorem name `{name}`")));
    }
    Ok(index)
}

fn case_proof<'a>(proof: &'a mut Proof, name: &str) -> Result<&'a mut Proof, Error> {
    let ProofKind::Induction { cases, .. } = &mut proof.kind else {
        return Err(proof
            .pos
            .error("the theorem proof is not a structural induction"));
    };
    let mut matches = cases.iter_mut().filter(|case| case.constructor == name);
    let selected = matches
        .next()
        .ok_or_else(|| proof.pos.error(format!("unknown induction case `{name}`")))?;
    if matches.next().is_some() {
        return Err(selected
            .pos
            .error(format!("ambiguous induction case `{name}`")));
    }
    Ok(&mut selected.proof)
}

fn auto_slot(proof: &Proof) -> Result<(Range<usize>, bool), Error> {
    let ProofKind::Auto { start, end, hints } = &proof.kind else {
        return Err(proof.pos.error("expected an `auto` proof slot"));
    };
    Ok((*start..*end, !hints.is_empty()))
}

fn fresh_name(reserved: &mut HashSet<String>, prefix: &str, next: &mut usize) -> String {
    loop {
        let name = format!("{prefix}{next}");
        *next += 1;
        if reserved.insert(name.clone()) {
            return name;
        }
    }
}

fn apply_and_reparse(
    source: &str,
    mut expected: Vec<Decl>,
    mut edits: Vec<Edit>,
    pos: Pos,
) -> Result<String, Error> {
    edits.sort_unstable_by_key(|edit| edit.span.start);
    let mut rendered = String::with_capacity(source.len());
    let mut cursor = 0;
    for edit in edits {
        let Some(prefix) = source.get(cursor..edit.span.start) else {
            return Err(pos.error("invalid or overlapping proof slots"));
        };
        if edit.span.is_empty() || source.get(edit.span.clone()).is_none() {
            return Err(pos.error("invalid proof slot"));
        }
        rendered.push_str(prefix);
        rendered.push_str(&edit.text);
        cursor = edit.span.end;
    }
    rendered.push_str(&source[cursor..]);

    let mut actual = parser::parse(&rendered)?;
    clear_declaration_positions(&mut expected);
    clear_declaration_positions(&mut actual);
    if actual != expected {
        return Err(pos.error("a proof edit changed source structure outside its selected slots"));
    }
    Ok(rendered)
}

fn clear_declaration_positions(declarations: &mut [Decl]) {
    for decl in declarations {
        decl.pos = Pos::default();
        match &mut decl.kind {
            DeclKind::Def(_, _, equations) => {
                for equation in equations {
                    equation.pos = Pos::default();
                }
            }
            DeclKind::Theorem { proof, .. } => clear_proof_positions(proof),
            _ => {}
        }
    }
}

fn clear_proof_positions(proof: &mut Proof) {
    proof.pos = Pos::default();
    match &mut proof.kind {
        ProofKind::Auto { start, end, .. } => {
            *start = 0;
            *end = 0;
        }
        ProofKind::Apply(_, groups) => {
            for argument in groups.iter_mut().flatten() {
                clear_proof_positions(argument);
            }
        }
        ProofKind::OrLeft(inner) | ProofKind::OrRight(inner) | ProofKind::Fun(_, inner) => {
            clear_proof_positions(inner);
        }
        ProofKind::Congr(_, _, proofs) => {
            for argument in proofs {
                clear_proof_positions(argument);
            }
        }
        ProofKind::Block(bindings, conclusion) => {
            for (_, value) in bindings {
                clear_proof_positions(value);
            }
            clear_proof_positions(conclusion);
        }
        ProofKind::Induction { cases, .. } => {
            for case in cases {
                case.pos = Pos::default();
                clear_proof_positions(&mut case.proof);
            }
        }
        ProofKind::Refl => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;
    use caffeine_kernel::syntax::{Expr, Hint};

    #[test]
    fn replaces_theorem_hole_and_preserves_utf8_and_trivia() {
        let source = "sort Θ // 🙂
theorem t(x: Θ) {
    show P(x)
    search { trigger step(x) on P(x) use step, other } auto // untouched
}
sort Next
";
        let declarations = parse(source).unwrap();
        let DeclKind::Theorem { proof, .. } = &declarations[1].kind else {
            panic!("expected theorem");
        };
        let ProofKind::Auto { start, end, hints } = &proof.kind else {
            panic!("expected auto");
        };
        assert_eq!(
            &source[*start..*end],
            "search { trigger step(x) on P(x) use step, other } auto"
        );
        assert_eq!(
            hints,
            &[
                Hint::Trigger {
                    lemma: "step".into(),
                    params: vec!["x".into()],
                    pattern: Expr::App("P".into(), vec![Expr::Name("x".into())]),
                },
                Hint::Use("step".into()),
                Hint::Use("other".into()),
            ]
        );
        let filled = fill(
            source,
            &declarations,
            "t",
            &[(None, " // leading\nstep(x) // trailing".into())],
        )
        .unwrap();
        let expected = format!(
            "{}proof {{ exact step(x) }}{}",
            &source[..*start],
            &source[*end..]
        );
        assert_eq!(filled, expected);
    }

    const INDUCTION: &str = "data E = Leaf | Fork(E, E) | Twig
theorem branches(e: E) {
    show f(e) = f(e)
    proof {
        induction e {
            Leaf => auto
            Fork(l,r) with left,right => search { use lemma } auto
            Twig => refl
        }
    }
}
theorem sibling(e: E) { show P(e) auto }
";

    #[test]
    fn fills_case_slots_in_source_order_and_keeps_sibling_proofs() {
        let declarations = parse(INDUCTION).unwrap();
        let filled = fill(
            INDUCTION,
            &declarations,
            "branches",
            &[
                (Some("Fork".into()), "lemma(l)(left)".into()),
                (Some("Leaf".into()), "refl".into()),
            ],
        )
        .unwrap();
        let expected = INDUCTION
            .replace("Leaf => auto", "Leaf => exact refl")
            .replace("search { use lemma } auto", "exact lemma(l)(left)");
        assert_eq!(filled, expected);
    }

    #[test]
    fn rejects_auto_in_partial_proofs_and_incomplete_search_hints() {
        for source in [
            "theorem t(x: A) { show P(x) proof { exact lemma(auto) } }",
            "theorem t(x: A) { show P(x) proof { have h = auto exact h } }",
            "theorem t(x: A) { show P(x) proof { have h = lemma induction x { Leaf => auto } } }",
            "theorem t(x: A) { show P(x) search { use first, } auto }",
            "theorem t(x: A) { show P(x) search { trigger step(x) P(x) } auto }",
            "theorem t(x: A) { show P(x) search { use first } proof { exact first } }",
        ] {
            assert!(parse(source).is_err(), "{source}");
        }
    }

    #[test]
    fn rejects_misdirected_duplicate_and_malformed_edits() {
        let declarations = parse(INDUCTION).unwrap();
        for (selected, edits, expected) in [
            (
                "branches",
                vec![(Some("Twig".into()), "refl".into())],
                "expected an `auto`",
            ),
            (
                "branches",
                vec![(Some("Missing".into()), "refl".into())],
                "unknown induction case",
            ),
            (
                "branches",
                vec![(None, "refl".into())],
                "expected an `auto`",
            ),
            (
                "branches",
                vec![
                    (Some("Leaf".into()), "refl".into()),
                    (Some("Leaf".into()), "refl".into()),
                ],
                "more than one replacement",
            ),
            (
                "sibling",
                vec![(None, "refl } } sort Intruder".into())],
                "invalid replacement proof",
            ),
            (
                "sibling",
                vec![(None, "refl exact other".into())],
                "invalid replacement proof",
            ),
            (
                "sibling",
                vec![(None, "auto".into())],
                "invalid replacement proof",
            ),
        ] {
            let error = fill(INDUCTION, &declarations, selected, &edits).unwrap_err();
            assert!(error.message.contains(expected), "{}", error.message);
        }
        let changed = INDUCTION.replace("P(e) auto", "Q(e) auto");
        let error = fill(&changed, &declarations, "sibling", &[(None, "refl".into())]).unwrap_err();
        assert!(error.message.contains("no longer match"));
    }

    #[test]
    fn whole_file_comparison_catches_a_structurally_valid_appended_declaration() {
        let source = "sort A\ntheorem t(a: A) { show a = a auto }\n";
        let expected = parse(source).unwrap();
        let error = apply_and_reparse(
            source,
            expected,
            vec![Edit {
                span: source.len()..source.len(),
                text: "sort Added".into(),
            }],
            SOURCE_START,
        )
        .unwrap_err();
        assert!(error.message.contains("invalid proof slot"));

        let span = source.find("auto").unwrap()..source.len();
        let error = apply_and_reparse(
            source,
            parse(&source.replace("auto", "proof { exact refl }")).unwrap(),
            vec![Edit {
                span,
                text: "proof { exact refl } }\nsort Added\n".into(),
            }],
            SOURCE_START,
        )
        .unwrap_err();
        assert!(error.message.contains("changed source structure"));
    }

    #[test]
    fn builds_induction_scaffold_with_fresh_names_then_fills_it() {
        let source = "sort Num
data E = Leaf | Lit(Num) | Fork(E, E)
theorem t(e: E, field1: Num) requires ih1: P(e), h: Q(e) {
    show f(e) = f(e)
    auto
}
theorem sibling(e: E) { show P(e) search { use lemma } auto }
";
        let declarations = parse(source).unwrap();
        let scaffolded = scaffold(source, &declarations, "t", "e").unwrap();
        assert!(scaffolded.contains("induction e generalizing ih1, h"));
        assert!(scaffolded.contains("Leaf => auto"));
        assert!(scaffolded.contains("Lit(field2) => auto"));
        assert!(scaffolded.contains("Fork(field3, field4) with ih2, ih3 => auto"));
        assert!(
            scaffolded.ends_with("theorem sibling(e: E) { show P(e) search { use lemma } auto }\n")
        );
        let declarations = parse(&scaffolded).unwrap();
        let replacements = ["Leaf", "Lit", "Fork"].map(|name| (Some(name.into()), "refl".into()));
        let filled = fill(&scaffolded, &declarations, "t", &replacements).unwrap();
        assert_eq!(filled.matches("=> exact refl").count(), 3);
        assert!(
            scaffold(source, &parse(source).unwrap(), "t", "field1")
                .unwrap_err()
                .message
                .contains("not a declared datatype")
        );
        assert!(
            scaffold(source, &parse(source).unwrap(), "t", "missing")
                .unwrap_err()
                .message
                .contains("not a theorem parameter")
        );
        assert!(
            scaffold(source, &parse(source).unwrap(), "sibling", "e")
                .unwrap_err()
                .message
                .contains("unhinted theorem hole")
        );
    }
}
