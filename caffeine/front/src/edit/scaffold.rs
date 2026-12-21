use std::collections::HashSet;

use caffeine_kernel::syntax::{
    Case, Constructor, Decl, DeclKind, Error, Param, Pos, Proof, ProofKind,
};

use crate::lexer::{Kind, lex};

use super::{Edit, apply_and_reparse, auto_slot, current_declarations, declaration_index};

/// Replaces an unhinted theorem hole with structural induction case holes.
///
/// Field and induction-hypothesis names are fresh throughout the input. Each
/// theorem hypothesis is generalized. The generated scaffold requires kernel
/// validation before any case can be searched.
pub fn scaffold(source: &str, decls: &[Decl], theorem: &str, var: &str) -> Result<String, Error> {
    let mut expected = current_declarations(source, decls)?;
    let theorem = declaration_index(&expected, theorem)?;
    let (prior, remaining) = expected.split_at_mut(theorem);
    let declaration = &mut remaining[0];
    let DeclKind::Theorem {
        params,
        requires,
        proof,
        ..
    } = &mut declaration.kind
    else {
        return Err(declaration.pos.error("expected a theorem"));
    };
    let (span, hinted) = auto_slot(proof)?;
    let pos = proof.pos;
    if hinted {
        return Err(pos.error("automatic induction requires an unhinted theorem hole"));
    }

    let (sort, constructors) = induction_datatype(prior, params, var, pos)?;
    let generalizing: Vec<_> = requires.iter().map(|(name, _)| name.clone()).collect();
    let cases = scaffold_cases(source, constructors, sort, pos)?;
    let text = render_scaffold(var, &generalizing, &cases);
    proof.kind = ProofKind::Induction {
        var: var.to_owned(),
        generalizing,
        cases,
    };

    apply_and_reparse(source, expected, vec![Edit { span, text }], pos)
}

fn induction_datatype<'a>(
    prior: &'a [Decl],
    params: &'a [Param],
    var: &str,
    pos: Pos,
) -> Result<(&'a str, &'a [Constructor]), Error> {
    let parameter = params
        .iter()
        .find(|parameter| parameter.name == var)
        .ok_or_else(|| pos.error(format!("`{var}` is not a theorem parameter")))?;
    let sort = &parameter.sort;
    let data = prior
        .iter()
        .find(|decl| decl.name == *sort && matches!(decl.kind, DeclKind::Data(_)));
    let Some(Decl {
        kind: DeclKind::Data(constructors),
        ..
    }) = data
    else {
        return Err(pos.error(format!("`{sort}` is not a declared datatype")));
    };
    Ok((sort, constructors))
}

fn scaffold_cases(
    source: &str,
    constructors: &[Constructor],
    sort: &str,
    pos: Pos,
) -> Result<Vec<Case>, Error> {
    let mut reserved = source_names(source, pos)?;
    let mut next_field = 1;
    let mut next_hypothesis = 1;
    let mut cases = Vec::with_capacity(constructors.len());
    for constructor in constructors {
        let mut fields = Vec::new();
        let mut hypotheses = Vec::new();
        for field_sort in &constructor.fields {
            fields.push(fresh_name(&mut reserved, "field", &mut next_field));
            if field_sort == sort {
                hypotheses.push(fresh_name(&mut reserved, "ih", &mut next_hypothesis));
            }
        }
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
    Ok(cases)
}

fn source_names(source: &str, pos: Pos) -> Result<HashSet<String>, Error> {
    Ok(lex(source)
        .map_err(|_| pos.error("failed to read names in the checked source"))?
        .into_iter()
        .filter_map(|token| match token.kind {
            Kind::Word(word) => Some(word.to_owned()),
            _ => None,
        })
        .collect())
}

fn render_scaffold(var: &str, generalizing: &[String], cases: &[Case]) -> String {
    let mut text = format!("proof {{\n        induction {var}");
    if !generalizing.is_empty() {
        text.push_str(" generalizing ");
        text.push_str(&generalizing.join(", "));
    }
    text.push_str(" {\n");
    for case in cases {
        text.push_str("            ");
        text.push_str(&case.constructor);
        if !case.fields.is_empty() {
            text.push('(');
            text.push_str(&case.fields.join(", "));
            text.push(')');
        }
        if !case.hypotheses.is_empty() {
            text.push_str(" with ");
            text.push_str(&case.hypotheses.join(", "));
        }
        text.push_str(" => auto\n");
    }
    text.push_str("        }\n    }");
    text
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
