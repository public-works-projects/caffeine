//! R-STEPS-WRITER-02. Reconstruct typed source instances and combine
//! them with explicit equality lines. No proof status before full replay.
mod cases;
mod conclusions;
mod equality;
mod forest;
mod instances;
mod openings;
mod proof;
mod structural;

use super::{Task, query::Names};
use crate::trace::Trace;
use caffeine_steps::inspection::Formula;
use equality::Pool;
use instances::Instance;
use proof::Proof;
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) struct Line {
    pub text: String,
    pub offer: Option<usize>,
    observed: Value,
    reason: Option<String>,
    kind: &'static str,
    formula: String,
    premises: Vec<String>,
}

impl Line {
    pub fn framing(kind: &'static str, formula: String) -> Self {
        let text = if kind == "close" {
            kind.to_owned()
        } else {
            format!("{kind} {formula}")
        };
        Self {
            text,
            offer: None,
            observed: Value::Null,
            reason: None,
            kind,
            formula,
            premises: vec![],
        }
    }

    pub fn report(&self) -> Value {
        json!({"text":self.text,"observed":self.observed,"reason":self.reason,
            "constructed":{"kind":self.kind,"formula":self.formula,"premises":self.premises}})
    }
}

fn application(
    pool: &mut Pool,
    instance: &Formula,
    goal: &Formula,
    reason: String,
    observed: Value,
    offer: Option<usize>,
) -> Result<Line> {
    if matches!(instance, Formula::Implies(..)) {
        structural::alternatives(pool, instance, goal, &reason, &observed, offer)?;
    }
    let mut instance = instance;
    let mut premises = vec![];
    loop {
        // A whole citation can already meet the written goal by its key.
        // Keep the goal's authored tree and do not consume any conditions.
        if instance == goal {
            break;
        }
        if instance.same_key(goal) {
            instance = goal;
            break;
        }
        let Formula::Implies(h, tail) = instance else {
            break;
        };
        let count = structural::partial(h, tail, goal);
        for part in &h.parts()[..count.unwrap_or(h.parts().len())] {
            pool.require(part)?;
            premises.push(structural::key(part));
        }
        if count.is_some() {
            instance = goal;
            break;
        }
        instance = tail;
    }
    pool.output(instance, goal)?;
    let formula = structural::key(instance);
    let reason = format!("by {reason}");
    // Count both stored strings and the full line, even for an implication suffix.
    pool.reserve(
        formula.len()
            + instance.to_string().len()
            + 2 * reason.len()
            + 1
            + observed.to_string().len()
            + premises.iter().map(String::len).sum::<usize>(),
    )?;
    Ok(Line {
        text: format!("{instance} {reason}"),
        reason: Some(reason),
        kind: match offer {
            None => "local",
            Some(_) if observed.is_null() => "ground_rule",
            Some(_) => "application",
        },
        observed,
        offer,
        formula,
        premises,
    })
}

fn candidates<'a>(
    pool: &mut Pool,
    task: &Task<'_, 'a>,
    instances: &[Instance<'a>],
) -> Result<Vec<Line>> {
    let goal = task.goal;
    let mut lines = vec![];
    for fact in task.facts {
        if matches!(fact, Formula::Implies(..)) && fact != goal {
            lines.push(application(
                pool,
                fact,
                goal,
                fact.to_string(),
                Value::Null,
                None,
            )?);
        }
    }
    for entry in instances {
        lines.push(application(
            pool,
            &entry.formula,
            goal,
            entry.reason.clone(),
            entry.observed.clone(),
            Some(entry.offer),
        )?);
    }
    Ok(lines)
}

type Result<T> = std::result::Result<T, String>;

struct Work(usize);

impl Work {
    fn spend(&mut self, amount: usize) -> Result<()> {
        self.0 = self
            .0
            .checked_sub(amount)
            .ok_or("The writer reached its equality work limit")?;
        Ok(())
    }
}

enum Outcome {
    Solved(Vec<Line>),
    Blocked(String),
}

fn flat<'a>(task: &Task<'_, 'a>, instances: &[Instance<'a>], trace: &Trace) -> Result<Outcome> {
    // R-STEPS-26. Excluded middle proves a requested goal directly.
    // It never grants permission to start a branch.
    if let Some(pivot) = task.goal.lem_pivot() {
        let reason = format!("lem({pivot})");
        let split = Formula::Or(vec![pivot.clone(), Formula::Not(Box::new(pivot))]);
        return Ok(Outcome::Solved(vec![Line::inference(
            &split,
            reason,
            vec![],
            "lem",
        )]));
    }
    let mut pool = Pool::default();
    let mut known: BTreeSet<_> = task.facts.iter().map(structural::key).collect();
    for part in task.opening.into_iter().flat_map(Formula::parts) {
        known.insert(structural::key(part));
    }
    for atom in task
        .facts
        .iter()
        .chain(task.opening.into_iter().flat_map(Formula::parts))
        .filter_map(Formula::atom)
    {
        pool.record(atom)?;
    }
    pool.require(task.goal)?;
    let goal = structural::key(task.goal);
    let mut available = candidates(&mut pool, task, instances)?;
    available.append(&mut pool.structural);
    Proof::new(known, trace).derive(available, &pool, &goal, &task.scope.not_offered, |proof| {
        conclusions::finish(task, instances, proof)
    })
}

pub(super) fn plan<'a>(
    task: &Task<'_, 'a>,
    names: &Names<'a>,
    events: &[String],
    trace: &Trace,
) -> Result<Vec<Line>> {
    let (instances, skipped, limited) = instances::collect(task, names, events, trace);
    let result = match flat(task, &instances, trace) {
        Ok(Outcome::Solved(lines)) => Ok(lines),
        Ok(Outcome::Blocked(reason)) => match openings::plan(task, &instances, trace) {
            Ok(None) => cases::plan(task, &instances, trace).and_then(|plan| plan.ok_or(reason)),
            branch => branch.and_then(|plan| plan.ok_or(reason)),
        },
        Err(limit) => Err(limit),
    };
    result.map_err(|mut e| {
        if events.iter().any(|e| e.starts_with("truncated ")) {
            e.push_str(" Z3 observations were cut short. Some instances may be missing.");
        }
        if limited {
            e.push_str(" The writer reached its rule specialization limit.");
        }
        if skipped {
            e.push_str(" Some Z3 requests could not be linked to typed rule instances.");
        }
        e
    })
}
