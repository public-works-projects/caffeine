//! R-TERM-05. A finite source of recursive calls, separate from replay.
//! [Leino2012Induction] Leino, Automating Induction with an SMT Solver,
//! §5. Specialize the guarded hypothesis only after the kernel has settled
//! descent at the exact proposed use. Export the full conditional claim, including premises.
mod split;
pub(super) use split::split;
mod finish;
pub(super) use finish::with_arithmetic;
mod numeric;
mod trial;
use crate::{
    elaborate,
    parser::{Document, Slot},
    trace::Trace,
};
use caffeine_kernel::{
    Obligation,
    syntax::{Applied, Decl, DeclKind, Expr, Level, Param, ProofKind},
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

pub(super) const TRIALS: usize = 24;
pub(super) const ARITY: usize = 8;

#[derive(Default)]
pub(super) struct Plan {
    pub targets: BTreeSet<String>,
    pub calls: Vec<Call>,
    pub limited: bool,
    pub numeric: bool,
}

pub(super) struct Call {
    pub name: String,
    pub line: String,
    pub facts: Vec<Expr>,
    pub prerequisites: Vec<String>,
}

// A missing edge may have split a mutual group. A peer qualifies if adding
// the edge would close a cycle. Unrelated lemmas still require an offer.
fn targets(doc: &Document, caller: &str) -> BTreeSet<String> {
    let mut incoming = BTreeMap::<&str, Vec<&str>>::new();
    for proof in crate::termination::proofs(doc) {
        for item in elaborate::globals(proof) {
            incoming
                .entry(Applied::owner(&item.name))
                .or_default()
                .push(&proof.name);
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

pub(super) fn plan(
    source: &str,
    doc: &Document,
    goal: &Obligation,
    open: bool,
    trace: &Trace,
) -> Plan {
    let mut plan = Plan::default();
    let Some(caller) = doc.decls.iter().find(|d| d.name == goal.theorem) else {
        return plan;
    };
    let DeclKind::Theorem { proof, params, .. } = &caller.kind else {
        return plan;
    };
    let ProofKind::Measured { measure, .. } = &proof.kind else {
        return plan;
    };
    plan.numeric = measure
        .levels
        .iter()
        .any(|l| matches!(l, Level::Integer(_)));
    let search = trace.start(
        "recursive_search",
        json!({"spec": goal.theorem, "arm": goal.case, "check": goal.check, "numeric": plan.numeric}),
    );
    let targets = targets(doc, &goal.theorem);
    if !open {
        search.finish("skipped", json!({"reason": "closed"}));
        return Plan { targets, ..plan };
    }
    let Some(slot) = doc.slots.iter().find(|slot| slot.matches(goal)) else {
        search.finish("skipped", json!({"reason": "no_slot"}));
        return Plan { targets, ..plan };
    };
    let peers = doc
        .decls
        .iter()
        .filter(|d| d.name != goal.theorem && targets.contains(&d.name));
    let probe = Probe {
        source,
        slot,
        goal,
        trace,
    };
    let attempted = plan.discover(
        &probe,
        std::iter::once(caller).chain(peers),
        params,
        &proof.body().kind,
    );
    search.cost(json!({"attempted": attempted, "trial_limit": TRIALS, "max_arity": ARITY}));
    search.finish(
        if plan.limited { "exhausted" } else { "ok" },
        json!({"accepted": plan.calls.len(), "limited": plan.limited}),
    );
    plan.targets = targets;
    plan
}

impl Plan {
    fn discover<'a>(
        &mut self,
        probe: &Probe<'_>,
        targets: impl Iterator<Item = &'a Decl>,
        params: &[Param],
        body: &ProofKind,
    ) -> usize {
        let mut trials = TRIALS;
        let mut reserved = BTreeSet::new();
        for target in targets {
            let Some(formal) = measured_params(&target.kind) else {
                continue;
            };
            if probe.goal.hypotheses.contains_key(&target.name) {
                continue;
            }
            if formal.len() > ARITY || trials == 0 {
                self.limited = true;
                continue;
            }
            let key = Applied::key(&target.name, &target.sort_params);
            let tuples = candidates(probe.goal, params, formal, body, trials + 1, self.numeric);
            self.limited |= tuples.len() > trials;
            for (generator, args) in tuples.into_iter().take(trials) {
                trials -= 1;
                probe.candidate(self, &key, generator, &args, &mut reserved);
            }
        }
        TRIALS - trials
    }
}

struct Probe<'a> {
    source: &'a str,
    slot: &'a Slot,
    goal: &'a Obligation,
    trace: &'a Trace,
}

impl Probe<'_> {
    fn candidate(
        &self,
        plan: &mut Plan,
        target: &str,
        generator: &str,
        args: &[String],
        reserved: &mut BTreeSet<String>,
    ) {
        let line = format!("use {target}({})", args.join(", "));
        let step = self.trace.start(
            "recursive_candidate",
            json!({
                "source": "finite", "generator": generator, "target": target, "line": line,
            }),
        );
        let mut names = reserved.clone();
        let Some(call) = trial::validate(self, target, line, &mut names) else {
            step.finish("rejected", json!({}));
            return;
        };
        if plan
            .calls
            .iter()
            .any(|prev| prev.name == call.name && prev.facts == call.facts)
        {
            step.finish("skipped", json!({"reason": "duplicate_facts"}));
            return;
        }
        step.finish("accepted", json!({
            "lines": call.prerequisites.iter().chain(std::iter::once(&call.line)).collect::<Vec<_>>(),
            "facts": call.facts.len(),
        }));
        *reserved = names;
        plan.calls.push(call);
    }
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
fn finite(
    goal: &Obligation,
    params: &[Param],
    formal: &[Param],
    body: &ProofKind,
    limit: usize,
) -> Vec<Vec<String>> {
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
                tuple.push((*choice).clone());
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

type Candidate = (&'static str, Vec<String>);

fn candidates(
    goal: &Obligation,
    params: &[Param],
    formal: &[Param],
    body: &ProofKind,
    limit: usize,
    numeric: bool,
) -> Vec<Candidate> {
    let structural = finite(goal, params, formal, body, limit);
    if !numeric {
        return structural.into_iter().map(|t| ("structural", t)).collect();
    }
    interleave(structural, numeric::offsets(goal, params, formal, limit))
}

// Preserve the existing first structural choice and share the remaining
// bound fairly with integer terms, without charging duplicate tuples twice.
fn interleave(structural: Vec<Vec<String>>, offsets: Vec<Vec<String>>) -> Vec<Candidate> {
    let mut result = Vec::new();
    let mut a = structural.into_iter().map(|tuple| ("structural", tuple));
    let mut b = offsets.into_iter().map(|tuple| ("offset", tuple));
    while a.len() + b.len() > 0 {
        for (generator, tuple) in [a.next(), b.next()].into_iter().flatten() {
            if !result.iter().any(|(_, prev)| *prev == tuple) {
                result.push((generator, tuple));
            }
        }
    }
    result
}
