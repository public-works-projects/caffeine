use std::{collections::HashSet, ops::Range};

use caffeine_kernel::syntax::{Decl, DeclKind, Error, Pos, Proof, ProofKind};

use crate::parser;

mod scaffold;
#[cfg(test)]
mod tests;

pub use scaffold::scaffold;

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
        edits.push(replacement_edit(target, replacement, case.is_some())?);
    }

    apply_and_reparse(source, expected, edits, pos)
}

fn replacement_edit(target: &mut Proof, replacement: &str, in_case: bool) -> Result<Edit, Error> {
    let (span, _) = auto_slot(target)?;
    let (new, spelling) = parser::proof_expression(replacement).map_err(|error| {
        target.pos.error(format!(
            "invalid replacement proof at {}:{} ({})",
            error.pos.line, error.pos.column, error.message
        ))
    })?;
    let text = if in_case {
        *target = new;
        format!("exact {spelling}")
    } else {
        target.kind = ProofKind::Block(Vec::new(), Box::new(new));
        format!("proof {{ exact {spelling} }}")
    };
    Ok(Edit { span, text })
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
