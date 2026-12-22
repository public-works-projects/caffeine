//! Call edges use resolved proof labels. The replay itself checks each use;
//! the graph has no authority to add facts or certify an application.
use crate::syntax::{Decl, DeclKind, Proof, ProofKind};
use crate::{components, declaration_groups};
use std::collections::BTreeMap;

pub(super) enum Unit<'a> {
    Ordinary(&'a [Decl]),
    Recursive(Vec<&'a Decl>),
}

impl<'a> Unit<'a> {
    pub(super) fn find(&self, name: &str) -> Option<&'a Decl> {
        match self {
            Self::Ordinary(decls) => decls.iter().find(|d| d.name == name),
            Self::Recursive(members) => members.iter().copied().find(|d| d.name == name),
        }
    }
}

pub(super) fn schedule(declarations: &[Decl]) -> Vec<Unit<'_>> {
    let units = declaration_groups(declarations).collect::<Vec<_>>();
    let edges = call_edges(&units);
    let sccs = components(&edges);
    let mut owners = vec![0; units.len()];
    for (index, scc) in sccs.iter().enumerate() {
        for &i in scc {
            owners[i] = index;
        }
    }
    dependency_order(&edges, &sccs, &owners)
        .into_iter()
        .map(|id| {
            let scc = &sccs[id];
            let first = scc[0];
            if scc.len() > 1 || edges[first].contains(&first) {
                Unit::Recursive(scc.iter().map(|&i| &units[i][0]).collect())
            } else {
                Unit::Ordinary(units[first])
            }
        })
        .collect()
}

fn call_edges(units: &[&[Decl]]) -> Vec<Vec<usize>> {
    let mut by_name = BTreeMap::new();
    for (i, unit) in units.iter().enumerate() {
        if let DeclKind::Theorem { proof, .. } = &unit[0].kind
            && !matches!(proof.kind, ProofKind::Todo)
        {
            by_name.entry(unit[0].name.as_str()).or_insert(i);
        }
    }
    units
        .iter()
        .enumerate()
        .map(|(index, unit)| {
            let mut edges = Vec::new();
            if let DeclKind::Theorem {
                proof, requires, ..
            } = &unit[0].kind
            {
                // An explicitly measured induction authorizes its implicit
                // child applications with the same rule as explicit uses.
                if matches!(proof.kind, ProofKind::Measured { .. })
                    && matches!(proof.body().kind, ProofKind::Induction { .. })
                {
                    edges.push(index);
                }
                let mut add = |body: &Proof, local: &[String]| {
                    if let ProofKind::Close { lines, .. } = &body.kind {
                        edges.extend(
                            lines
                                .iter()
                                .filter_map(crate::syntax::ProofLine::as_use)
                                .filter(|call| {
                                    !local.contains(&call.name)
                                        && !requires.iter().any(|(n, _)| n == &call.name)
                                })
                                .filter_map(|call| by_name.get(call.name.as_str()).copied()),
                        );
                    }
                };
                match &proof.body().kind {
                    ProofKind::Match { cases, .. } | ProofKind::Induction { cases, .. } => {
                        for case in cases {
                            add(&case.proof, &case.hypotheses);
                        }
                    }
                    _ => add(proof.body(), &[]),
                }
            }
            edges.sort_unstable();
            edges.dedup();
            edges
        })
        .collect()
}

// Start components in declaration order. Any as-yet unchecked dependencies
// move ahead of that component. Independent later units remain in place.
fn dependency_order(edges: &[Vec<usize>], sccs: &[Vec<usize>], owners: &[usize]) -> Vec<usize> {
    let mut visited = vec![false; sccs.len()];
    let mut order = Vec::with_capacity(sccs.len());
    let mut stack = Vec::new();
    for &root in owners {
        stack.push((root, false));
        while let Some((id, exit)) = stack.pop() {
            if exit {
                order.push(id);
            } else if !std::mem::replace(&mut visited[id], true) {
                stack.push((id, true));
                for &member in sccs[id].iter().rev() {
                    stack.extend(edges[member].iter().rev().map(|&to| (owners[to], false)));
                }
            }
        }
    }
    order
}
