//! R-TERM-05. A finite source of recursive calls, separate from replay.
//! [Leino2012Induction] Leino, Automating Induction with an SMT Solver,
//! §5. Specialize the guarded hypothesis only after the kernel has settled
//! structural descent. Export the full conditional claim, including premises.
use crate::{
    elaborate,
    parser::{self, Document, Slot},
};
use caffeine_kernel::{
    Obligation, close_cases,
    syntax::{DeclKind, Expr, Param, ProofKind},
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) const TRIALS: usize = 24;
pub(super) const ARITY: usize = 8;

#[derive(Default)]
pub(super) struct Plan {
    pub targets: BTreeSet<String>,
    pub calls: Vec<Call>,
    pub limited: bool,
}

pub(super) struct Call {
    pub name: String,
    pub line: String,
    pub facts: Vec<Expr>,
}

// A missing edge may have split a mutual group. A peer qualifies if adding
// the edge would close a cycle. Unrelated lemmas still require an offer.
fn targets(doc: &Document, caller: &str) -> BTreeSet<String> {
    let mut incoming = BTreeMap::<&str, Vec<&str>>::new();
    for proof in crate::termination::proofs(doc) {
        for item in elaborate::globals(proof) {
            incoming.entry(&item.name).or_default().push(&proof.name);
        }
    }
    let mut found = BTreeSet::new();
    let mut pending = vec![caller];
    while let Some(name) = pending.pop() {
        if found.insert(name.to_owned()) {
            pending.extend(incoming.remove(name).unwrap_or_default());
        }
    }
    found
}

pub(super) fn plan(source: &str, doc: &Document, goal: &Obligation, open: bool) -> Plan {
    let mut plan = Plan::default();
    let Some(caller) = doc.decls.iter().find(|d| d.name == goal.theorem) else {
        return plan;
    };
    let DeclKind::Theorem { proof, params, .. } = &caller.kind else {
        return plan;
    };
    if !matches!(proof.kind, ProofKind::Measured { .. }) {
        return plan;
    }
    plan.targets = targets(doc, &goal.theorem);
    if !open {
        return plan;
    }
    let Some(slot) = doc.slots.iter().find(|slot| slot.matches(goal)) else {
        return plan;
    };
    let peers = doc
        .decls
        .iter()
        .filter(|d| d.name != goal.theorem && plan.targets.contains(&d.name));
    let mut trials = TRIALS;
    for target in std::iter::once(caller).chain(peers) {
        let Some(formal) = measured_params(&target.kind) else {
            continue;
        };
        if goal.hypotheses.contains_key(&target.name) {
            continue;
        }
        if formal.len() > ARITY || trials == 0 {
            plan.limited = true;
            continue;
        }
        let tuples = finite(goal, params, formal, &proof.body().kind, trials + 1);
        plan.limited |= tuples.len() > trials;
        for args in tuples.into_iter().take(trials) {
            trials -= 1;
            let line = format!("use {}({})", target.name, args.join(", "));
            if let Some(facts) = validate(source, slot, goal, &target.name, &line) {
                plan.calls.push(Call {
                    name: target.name.clone(),
                    line,
                    facts,
                });
            }
        }
    }
    plan
}

fn measured_params(kind: &DeclKind) -> Option<&[Param]> {
    match kind {
        DeclKind::Theorem { params, proof, .. }
            if matches!(proof.kind, ProofKind::Measured { .. }) =>
        {
            Some(params)
        }
        _ => None,
    }
}

// Enumerate only parameter and constructor field names. Try unchanged
// positions first. The bounded product also covers same-sort permutations.
fn finite<'a>(
    goal: &'a Obligation,
    params: &'a [Param],
    formal: &[Param],
    body: &'a ProofKind,
    limit: usize,
) -> Vec<Vec<&'a str>> {
    if formal.is_empty() {
        return vec![];
    }
    let fields = match body {
        ProofKind::Match { cases, .. } | ProofKind::Induction { cases, .. } => cases
            .iter()
            .find(|c| Some(&c.constructor) == goal.case.as_ref())
            .map(|c| c.fields.as_slice())
            .unwrap_or_default(),
        ProofKind::Close { .. } | ProofKind::Guarded { .. } => &[],
        _ => return vec![],
    };
    let mut tuples = vec![vec![]];
    for (i, param) in formal.iter().enumerate() {
        let choices = params
            .get(i)
            .into_iter()
            .map(|p| &p.name)
            .chain(fields)
            .chain(
                params
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, p)| &p.name),
            )
            .filter(|n| goal.locals.get(*n) == Some(&param.sort))
            .take(limit)
            .collect::<Vec<_>>();
        let mut next = Vec::new();
        'product: for prefix in &tuples {
            for choice in &choices {
                let mut tuple = prefix.clone();
                tuple.push(choice.as_str());
                next.push(tuple);
                if next.len() == limit {
                    break 'product;
                }
            }
        }
        tuples = next;
    }
    tuples
}

// Re-elaborate the tentative source so the kernel sees any new cycle.
// Keep the submitted facts and the checked preview separate.
fn validate(
    source: &str,
    slot: &Slot,
    goal: &Obligation,
    name: &str,
    line: &str,
) -> Option<Vec<Expr>> {
    let trial = parser::insert(source, slot, &[line.to_owned()]);
    if trial == source {
        return None;
    }
    let doc = parser::parse(&trial).ok()?;
    let cases = close_cases(&doc.decls, &goal.theorem).ok()?;
    let case = cases
        .iter()
        .find(|c| c.goal.case == goal.case)
        .or_else(|| {
            super::progress::opened_arms(
                &doc,
                &goal.theorem,
                &cases,
                goal.case.as_deref(),
                goal.check,
            )
            .then(|| &cases[0])
        })?;
    let (prefix, rest) = case.goal.instances.split_at_checked(goal.instances.len())?;
    let (_, actual, facts) = rest.first()?;
    (actual == name
        && prefix == goal.instances
        && !facts.is_empty()
        && !goal
            .instances
            .iter()
            .any(|(_, n, fs)| n == name && fs == facts))
    .then(|| facts.clone())
}
