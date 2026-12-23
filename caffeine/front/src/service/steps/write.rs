//! R-STEPS-WRITER-01. Local bounded heuristic using only R-STEPS-04/05
//! eliminations. A first producer reads earlier facts only. Slicing this
//! list backwards from the exact goal therefore preserves replay order.
use super::{Task, query::Names};
use crate::trace::Trace;
use caffeine_steps::inspection::{Formula, Term};
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) struct Line {
    pub text: String,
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
    mut instance: &Formula,
    goal: &Formula,
    reason: String,
    observed: Value,
    kind: &'static str,
) -> Line {
    let mut premises = vec![];
    while instance != goal {
        let Formula::Implies(h, tail) = instance else {
            break;
        };
        premises.push(h.to_string());
        instance = tail;
    }
    let formula = instance.to_string();
    let reason = format!("by {reason}");
    Line {
        text: format!("{formula} {reason}"),
        reason: Some(reason),
        observed,
        kind,
        formula,
        premises,
    }
}

fn requested<'a>(
    task: &Task<'_, 'a>,
    names: &Names<'a>,
    event: &str,
    index: usize,
    fuel: &mut usize,
) -> Option<Line> {
    let prefix = task.scope;
    let (id, args) = names.binding(prefix, event)?;
    let rule = &prefix.rules[id];
    let instance = prefix.instance(rule, &args, fuel)?;
    let seen = json!({"event":index,"rule":rule.name,
        "arguments":args.iter().map(ToString::to_string).collect::<Vec<_>>()});
    let reason = Term {
        name: rule.name,
        args: Some(args),
    }
    .to_string();
    Some(application(
        &instance,
        task.goal,
        reason,
        seen,
        "application",
    ))
}

fn candidates<'a>(
    task: &Task<'_, 'a>,
    names: &Names<'a>,
    events: &[String],
    trace: &Trace,
) -> Vec<Line> {
    let goal = task.goal;
    let mut lines = vec![];
    for fact in task.facts {
        if fact.atom().is_none() && fact != goal {
            lines.push(application(
                fact,
                goal,
                fact.to_string(),
                Value::Null,
                "local",
            ));
        }
    }
    for rule in &task.scope.rules {
        if rule.params.is_empty() {
            lines.push(application(
                &rule.statement,
                goal,
                format!("{}()", rule.name),
                Value::Null,
                "ground_rule",
            ));
        }
    }
    let mut fuel = 65536;
    for (i, event) in events.iter().enumerate() {
        if !event.starts_with("requested ") {
            continue;
        }
        let step = trace.start("steps_instance", json!({"event":i}));
        if let Some(line) = requested(task, names, event, i, &mut fuel) {
            step.finish("linked", line.observed.clone());
            lines.push(line);
        } else {
            step.finish("skipped", json!({"remaining_nodes":fuel}));
        }
        if fuel == 0 {
            break;
        }
    }
    lines
}

fn derive(
    mut todo: Vec<Line>,
    mut known: BTreeSet<String>,
    goal: &str,
    trace: &Trace,
) -> Option<Vec<Line>> {
    let mut made = vec![];
    let mut budget = 65536usize;
    while !known.contains(goal) {
        let mut deferred = vec![];
        let before = made.len();
        for line in todo {
            budget = budget.checked_sub(1)?;
            if known.contains(&line.formula) {
                continue;
            }
            let missing = line.premises.iter().find(|p| !known.contains(*p));
            let step = trace.start(
                "steps_apply",
                json!({"event":line.observed["event"],"kind":line.kind}),
            );
            if let Some(p) = missing {
                step.finish("deferred", json!({"missing":p}));
                deferred.push(line);
            } else {
                step.finish("derived", json!({"premises":line.premises}));
                known.insert(line.formula.clone());
                made.push(line);
                if known.contains(goal) {
                    break;
                }
            }
        }
        if before == made.len() {
            return None;
        }
        todo = deferred;
    }
    let mut need = BTreeSet::from([goal.to_owned()]);
    let mut selected = vec![];
    for line in made.into_iter().rev() {
        if need.remove(&line.formula) {
            need.extend(line.premises.iter().cloned());
            selected.push(line);
        }
    }
    selected.reverse();
    Some(selected)
}

pub(super) fn plan<'a>(
    task: &Task<'_, 'a>,
    names: &Names<'a>,
    events: &[String],
    trace: &Trace,
) -> Option<Vec<Line>> {
    let mut known: BTreeSet<_> = task.facts.iter().map(ToString::to_string).collect();
    if let Some(h) = task.opening {
        known.insert(h.to_string());
    }
    let goal = task.goal.to_string();
    let available = candidates(task, names, events, trace);
    derive(available, known, &goal, trace)
}
