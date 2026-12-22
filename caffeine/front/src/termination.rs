//! Diagnostics and on-demand search. Only the kernel checks certificates.
mod edits;
mod search;
use crate::{elaborate, parser::Document};
use caffeine_kernel::{
    CallRow, check,
    syntax::{Decl, DeclKind, Expr, Level, Measure, Param, ProofKind},
    termination::Relation,
    termination_rows,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn proofs(doc: &Document) -> Vec<&Decl> {
    doc.decls
        .iter()
        .filter(|d| {
            matches!(&d.kind,
        DeclKind::Theorem{proof,..} if !matches!(proof.kind,ProofKind::Todo))
        })
        .collect()
}

pub(crate) fn attach(doc: &Document, value: &mut Value) {
    attach_groups(doc, value, None);
}

pub(crate) fn attach_source(doc: &Document, source: &str, value: &mut Value) {
    let mut edits = edits::Proposals::new(doc, source);
    attach_groups(doc, value, Some(&mut edits));
    edits.finish(value);
}

fn attach_groups(doc: &Document, value: &mut Value, mut edits: Option<&mut edits::Proposals<'_>>) {
    let proofs = proofs(doc);
    let data: BTreeSet<_> = doc
        .decls
        .iter()
        .filter(|d| matches!(d.kind, DeclKind::Data(_)))
        .map(|d| d.name.as_str())
        .collect();
    let mut groups = vec![];
    for component in elaborate::groups(&proofs) {
        let members: Vec<_> = component.iter().map(|&i| proofs[i]).collect();
        let first = members[0];
        if members.len() == 1 && !recursive(first) {
            continue;
        }
        groups.push(inspect(doc, &members, &data, edits.as_deref_mut()));
    }
    value["groups"] = json!(groups);
    value["partial_definitions"] = json!(
        partial(doc)
            .map(|(name, missing)| json!({
                "name":name, "missing":missing
            }))
            .collect::<Vec<_>>()
    );
}

fn recursive(d: &Decl) -> bool {
    matches!(&d.kind, DeclKind::Theorem{proof,..} if matches!(proof.kind,ProofKind::Induction{..}|ProofKind::Measured{..}))
        || elaborate::globals(d).iter().any(|item| item.name == d.name)
}

fn has_numeric_measure(decl: &Decl) -> bool {
    let DeclKind::Theorem { proof, .. } = &decl.kind else {
        return false;
    };
    matches!(&proof.kind, ProofKind::Measured { measure, .. }
        if measure.levels.iter().any(|level| matches!(level, Level::Integer(_))))
}

fn inspect(
    doc: &Document,
    members: &[&Decl],
    data: &BTreeSet<&str>,
    edits: Option<&mut edits::Proposals<'_>>,
) -> Value {
    let names: Vec<_> = members.iter().map(|d| d.name.as_str()).collect();
    let params: Vec<_> = members
        .iter()
        .map(|d| match &d.kind {
            DeclKind::Theorem { params, .. } => params.as_slice(),
            _ => unreachable!(),
        })
        .collect();
    let labels: BTreeMap<_, _> = names
        .iter()
        .zip(&params)
        .map(|(n, p)| (n, p.iter().map(|x| &x.name).collect::<Vec<_>>()))
        .collect();
    let mut result =
        json!({"members":names,"parameters":labels,"rows":null,"error":null,"proposal":null});
    let checked = edits
        .as_ref()
        .is_some_and(|p| p.all_checked || check(&doc.decls, Some(names[0])).is_ok());
    if edits.is_some() {
        result["checked"] = json!(checked);
        result["proposal_source"] = Value::Null;
    }
    match termination_rows(&doc.decls, names[0]) {
        Err(e) => {
            result["error"] = json!({"line":e.pos.line,"column":e.pos.column,"message":e.message})
        }
        Ok(rows) => {
            result["rows"] = json!(rows.iter().map(row_json).collect::<Vec<_>>());
            if let Some(edits) = edits
                && !checked
                && !rows.is_empty()
                && !members.iter().any(|decl| has_numeric_measure(decl))
                && let Some(lines) = proposal(&names, &params, data, rows)
            {
                result["proposal_source"] = json!(edits.group(doc, &lines));
                result["proposal"] = json!(lines);
            }
        }
    }
    result
}

fn row_json(row: &CallRow) -> Value {
    let matrix: Vec<Vec<_>> = row
        .relations
        .iter()
        .map(|r| {
            r.iter()
                .map(|entry| match entry {
                    Relation::Same => "same",
                    Relation::Smaller => "smaller",
                    Relation::Unknown => "unknown",
                })
                .collect()
        })
        .collect();
    json!({"caller":row.caller,"callee":row.callee,"case":row.case,"line":row.pos.line,
        "column":row.pos.column,"implicit":row.implicit,"relations":matrix})
}

fn proposal<'a>(
    names: &[&'a str],
    params: &[&[Param]],
    data: &BTreeSet<&str>,
    rows: Vec<CallRow>,
) -> Option<BTreeMap<&'a str, String>> {
    let positions: Vec<Vec<_>> = params
        .iter()
        .map(|ps| {
            ps.iter()
                .enumerate()
                .filter(|(_, p)| data.contains(p.sort.as_str()))
                .map(|(i, _)| i)
                .collect()
        })
        .collect();
    let index = |name: &str| names.iter().position(|&n| n == name);
    let calls: Vec<_> = rows
        .into_iter()
        .map(|r| Some((index(&r.caller)?, index(&r.callee)?, r.relations)))
        .collect::<Option<_>>()?;
    let measures = search::propose(&positions, &calls)?;
    names
        .iter()
        .zip(params)
        .zip(measures)
        .map(|((&name, params), m)| Some((name, render(params, &m)?)))
        .collect()
}

fn render(params: &[Param], measure: &Measure) -> Option<String> {
    let mut levels = measure
        .levels
        .iter()
        .map(|level| {
            let kind = match level {
                Level::Param(i) => return Some(params[*i].name.clone()),
                Level::Integer(_) => return None,
                Level::Max(_) => "max",
                Level::Min(_) => "min",
                Level::Multiset(_) => "multiset",
            };
            let list = level
                .indices()
                .iter()
                .map(|&i| params[i].name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            Some(format!("{kind}({list})"))
        })
        .collect::<Option<Vec<_>>>()?
        .join(", ");
    if levels.is_empty() {
        return Some(format!("decreases rank {}", measure.rank));
    }
    if measure.rank != 0 {
        levels.push_str(&format!(" rank {}", measure.rank));
    }
    Some(format!("decreases {levels}"))
}

pub(crate) fn partial(doc: &Document) -> impl Iterator<Item = (&str, Vec<&str>)> {
    let types: BTreeMap<_, _> = doc
        .decls
        .iter()
        .filter_map(|d| match &d.kind {
            DeclKind::Data(cs) => Some((&d.name, cs)),
            _ => None,
        })
        .collect();
    doc.decls.iter().filter_map(move |d| {
        let DeclKind::Def(params, _, eqs) = &d.kind else {
            return None;
        };
        let Expr::App(_, args) = &eqs.first()?.lhs else {
            return None;
        };
        for (i, (p, arg)) in params.iter().zip(args).enumerate() {
            let Some(cs) = types.get(&p.sort) else {
                continue;
            };
            if !cs.iter().any(|c| head(arg) == Some(&c.name)) {
                continue;
            }
            let seen: BTreeSet<_> = eqs
                .iter()
                .filter_map(|e| match &e.lhs {
                    Expr::App(_, args) => head(args.get(i)?),
                    _ => None,
                })
                .collect();
            let missing: Vec<_> = cs
                .iter()
                .filter(|c| !seen.contains(&c.name))
                .map(|c| c.name.as_str())
                .collect();
            return (!missing.is_empty()).then_some((d.name.as_str(), missing));
        }
        None
    })
}

fn head(e: &Expr) -> Option<&String> {
    match e {
        Expr::App(name, _) | Expr::Name(name) => Some(name),
        _ => None,
    }
}
