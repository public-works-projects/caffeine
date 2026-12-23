//! Working surface conveniences. Only ordinary checked clause applications
//! and proof declarations reach replay. No search hint is a dependency.
use crate::parser::Document;
use caffeine_kernel::syntax::{
    Applied, Decl, DeclKind, Equation, Error, Expr, Proof, ProofKind, ProofLine, Use,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn prepare(
    doc: &mut Document,
    statements_only: bool,
    builtins: &[Decl],
) -> Result<(), Error> {
    let mut declarations = Vec::new();
    let mut proofs = Vec::new();
    for d in std::mem::take(&mut doc.decls) {
        match &d.kind {
            DeclKind::Theorem { proof, .. } if !matches!(proof.kind, ProofKind::Todo) => {
                proofs.push(d)
            }
            _ => declarations.push(d),
        }
    }
    order_ranks(&mut declarations);
    if statements_only {
        // Keep declarations in the same order as for replay, but never
        // expand proof-local uses or infer dependencies from a proof body.
        for mut d in proofs {
            if let DeclKind::Theorem { proof, .. } = &mut d.kind {
                proof.kind = ProofKind::Todo;
            }
            declarations.push(d);
        }
        doc.decls = declarations;
        return Ok(());
    }
    let constructors = declarations
        .iter()
        .chain(builtins)
        .filter_map(|d| match &d.kind {
            DeclKind::Data(ctors) => Some(ctors),
            _ => None,
        })
        .flatten()
        .map(|c| c.name.as_str())
        .collect();
    let defs: BTreeMap<_, _> = declarations
        .iter()
        .chain(builtins)
        .filter_map(|d| match &d.kind {
            DeclKind::Def(_, _, equations) => Some((d.name.as_str(), equations)),
            _ => None,
        })
        .collect();
    for d in &mut proofs {
        if let DeclKind::Theorem { proof, .. } = &mut d.kind {
            for item in uses_mut(proof) {
                if let Some(clauses) = defs.get(item.name.as_str()) {
                    expand(item, clauses, &constructors)?;
                }
            }
        }
    }
    declarations.extend(order(proofs));
    doc.decls = declarations;
    Ok(())
}

fn uses_mut(proof: &mut Proof) -> Vec<&mut Use> {
    match &mut proof.kind {
        // Integer measures are ordinary terms. Equation shorthand expands
        // only an explicit `use` in the proof body.
        ProofKind::Measured { proof, .. } => uses_mut(proof),
        ProofKind::Match { cases, .. } | ProofKind::Induction { cases, .. } => cases
            .iter_mut()
            .flat_map(|c| uses_mut(&mut c.proof))
            .collect(),
        ProofKind::Close { lines, .. } => {
            lines.iter_mut().filter_map(ProofLine::as_use_mut).collect()
        }
        ProofKind::Guarded { prefix, arms, .. } => prefix
            .iter_mut()
            .filter_map(ProofLine::as_use_mut)
            .chain(arms.iter_mut().flat_map(|arm| uses_mut(&mut arm.proof)))
            .collect(),
        ProofKind::Todo => vec![],
    }
}

pub(crate) fn globals(decl: &Decl) -> Vec<&Use> {
    let DeclKind::Theorem {
        proof, requires, ..
    } = &decl.kind
    else {
        return vec![];
    };
    let mut result = Vec::new();
    proof.visit_lines(|lines, labels| {
        result.extend(lines.iter().filter_map(ProofLine::as_use).filter(|item| {
            !labels.contains(&item.name) && !requires.iter().any(|(label, _)| label == &item.name)
        }));
    });
    result
}

fn quantified(expr: &Expr) -> bool {
    match expr {
        Expr::Forall(..) => true,
        Expr::App(_, args) => args.iter().any(quantified),
        Expr::Imp(a, b) | Expr::Or(a, b) | Expr::Eq(a, b) => quantified(a) || quantified(b),
        _ => false,
    }
}

fn parts(term: &Expr) -> Option<(&str, &[Expr])> {
    match term {
        Expr::App(f, args) => Some((f, args)),
        Expr::Name(f) => Some((f, &[])),
        _ => None,
    }
}

fn expand(
    item: &mut Use,
    clauses: &[Equation],
    constructors: &BTreeSet<&str>,
) -> Result<(), Error> {
    'clause: for eq in clauses {
        let Some((_, pats)) = parts(&eq.lhs) else {
            continue;
        };
        if pats.len() != item.args.len() {
            continue;
        }
        let mut suffix = None;
        let mut args = vec![];
        for (pat, arg) in pats.iter().zip(&item.args) {
            if let Some((c, fields)) = parts(pat)
                && constructors.contains(Applied::owner(c))
            {
                let Some((actual, xs)) = parts(arg) else {
                    continue 'clause;
                };
                if c != actual || fields.len() != xs.len() {
                    continue 'clause;
                }
                suffix = Some(Applied::owner(c));
                args.extend_from_slice(xs);
            } else {
                args.push(arg.clone());
            }
        }
        if quantified(&eq.rhs) {
            let stem = suffix.map_or_else(|| item.name.clone(), |c| format!("{}_{c}", item.name));
            return Err(item.pos.error(format!(
                "Select a direction with use {}_forward or use {}_backward",
                stem, stem
            )));
        }
        item.name = format!("{}_{}", item.name, suffix.unwrap_or("eq"));
        item.args = args;
        return Ok(());
    }
    Err(item.pos.error(format!(
        "No matching equation for '{}'. Supply the constructor arguments.",
        item.name
    )))
}

// Use the kernel's component decomposition for stable display. The
// kernel independently resolves and validates all edges at admission.
pub(crate) fn groups(proofs: &[&Decl]) -> Vec<Vec<usize>> {
    let index: BTreeMap<_, _> = proofs
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    let edges: Vec<Vec<_>> = proofs
        .iter()
        .map(|d| {
            globals(d)
                .iter()
                .filter_map(|item| index.get(Applied::owner(&item.name)).copied())
                .collect()
        })
        .collect();
    let components = caffeine_kernel::components(&edges);
    let mut owner = vec![0; proofs.len()];
    for (id, group) in components.iter().enumerate() {
        for &i in group {
            owner[i] = id;
        }
    }
    let mut sorted = Vec::new();
    let mut visited = BTreeSet::new();
    for &root in &owner {
        let mut pending = vec![(root, false)];
        while let Some((id, exit)) = pending.pop() {
            if exit {
                sorted.push(components[id].clone());
            } else if visited.insert(id) {
                pending.push((id, true));
                for &i in components[id].iter().rev() {
                    pending.extend(edges[i].iter().rev().map(|&j| (owner[j], false)));
                }
            }
        }
    }
    sorted
}

fn order(proofs: Vec<Decl>) -> Vec<Decl> {
    let components = groups(&proofs.iter().collect::<Vec<_>>());
    let mut remaining = proofs.into_iter().map(Some).collect::<Vec<_>>();
    components
        .into_iter()
        .flatten()
        .map(|i| remaining[i].take().unwrap())
        .collect()
}

fn order_ranks(declarations: &mut Vec<Decl>) {
    // Keep synthetic conditional ranks from separating datatype blocks.
    let mut ranks = Vec::new();
    declarations.retain(|d| {
        if d.name.starts_with("$ite.") {
            ranks.push(d.clone());
            false
        } else {
            true
        }
    });
    for rank in ranks.into_iter().rev() {
        let owner = rank.name.trim_start_matches("$ite.");
        if let Some(i) = declarations.iter().position(|d| d.name == owner) {
            let end = i
                + 1
                + declarations[i + 1..]
                    .iter()
                    .take_while(|d| matches!(d.kind, DeclKind::Data(_)))
                    .count();
            declarations.insert(end, rank);
        }
    }
}
