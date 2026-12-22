//! Working surface conveniences. Only ordinary checked clause applications
//! and proof declarations reach replay. No search hint is a dependency.
use crate::parser::Document;
use caffeine_kernel::syntax::{Decl, DeclKind, Equation, Error, Expr, Proof, ProofKind, Use};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn prepare(doc: &mut Document) -> Result<(), Error> {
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
    let constructors = declarations
        .iter()
        .filter_map(|d| match &d.kind {
            DeclKind::Data(ctors) => Some(ctors),
            _ => None,
        })
        .flatten()
        .map(|c| c.name.as_str())
        .collect();
    let defs: BTreeMap<_, _> = declarations
        .iter()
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
    declarations.extend(order(proofs)?);
    doc.decls = declarations;
    Ok(())
}

fn uses_mut(proof: &mut Proof) -> Vec<&mut Use> {
    match &mut proof.kind {
        ProofKind::Induction { cases, .. } => cases
            .iter_mut()
            .flat_map(|c| uses_mut(&mut c.proof))
            .collect(),
        ProofKind::Close { uses, .. } => uses.iter_mut().collect(),
        ProofKind::Todo => vec![],
    }
}

pub(crate) fn globals<'a>(decl: &'a Decl) -> Vec<&'a Use> {
    let DeclKind::Theorem {
        proof, requires, ..
    } = &decl.kind
    else {
        return vec![];
    };
    let mut result = Vec::new();
    let mut collect = |p: &'a Proof, labels: &[String]| {
        if let ProofKind::Close { uses, .. } = &p.kind {
            result.extend(uses.iter().filter(|item| {
                !labels.contains(&item.name)
                    && !requires.iter().any(|(label, _)| label == &item.name)
            }));
        }
    };
    if let ProofKind::Induction { cases, .. } = &proof.kind {
        for case in cases {
            collect(&case.proof, &case.hypotheses);
        }
    } else {
        collect(proof, &[]);
    }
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
                && constructors.contains(c)
            {
                let Some((actual, xs)) = parts(arg) else {
                    continue 'clause;
                };
                if c != actual || fields.len() != xs.len() {
                    continue 'clause;
                }
                suffix = Some(c);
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

// Order acyclic uses for sequential replay. This is only a scheduling step.
// A cyclic use cannot enter the kernel as an assumption.
fn order(proofs: Vec<Decl>) -> Result<Vec<Decl>, Error> {
    let index: BTreeMap<_, _> = proofs
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    let mut counts = vec![0; proofs.len()];
    let mut callers = vec![vec![]; proofs.len()];
    let mut ready = BTreeSet::new();
    for (i, d) in proofs.iter().enumerate() {
        {
            for item in globals(d) {
                if let Some(&j) = index.get(item.name.as_str()) {
                    counts[i] += 1;
                    callers[j].push(i);
                }
            }
        }
        if counts[i] == 0 {
            ready.insert(i);
        }
    }
    let mut remaining: Vec<_> = proofs.into_iter().map(Some).collect();
    let mut sorted = vec![];
    while let Some(i) = ready.pop_first() {
        sorted.push(remaining[i].take().unwrap());
        for &j in &callers[i] {
            counts[j] -= 1;
            if counts[j] == 0 {
                ready.insert(j);
            }
        }
    }
    if let Some(d) = remaining.into_iter().flatten().next() {
        return Err(d.pos.error(format!("'{}' depends on a cycle. Proofs may use each other only on smaller arguments. A decrease certificate is required.",d.name)));
    }
    Ok(sorted)
}
