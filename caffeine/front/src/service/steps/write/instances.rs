//! Bind each requested event once, retaining its complete typed statement.
//! Additional contexts may reuse the same observation, never invent a term.
use super::{Names, Task, Trace};
use caffeine_steps::inspection::{Formula, Term};
use serde_json::{Value, json};

pub(super) struct Instance<'a> {
    pub formula: Formula<'a>,
    pub reason: String,
    pub observed: Value,
    pub offer: usize,
}

fn requested<'a>(
    task: &Task<'_, 'a>,
    names: &Names<'a>,
    event: &str,
    index: usize,
    fuel: &mut usize,
) -> Option<Instance<'a>> {
    let prefix = task.scope;
    let (id, args) = names.binding(prefix, event)?;
    let rule = &prefix.rules[id];
    let formula = prefix.instance(rule, &args, fuel)?;
    let seen = json!({"event":index,"rule":rule.name,
        "arguments":args.iter().map(ToString::to_string).collect::<Vec<_>>()});
    let reason = Term {
        name: rule.name,
        args: Some(args),
    }
    .to_string();
    Some(Instance {
        formula,
        reason,
        observed: seen,
        offer: id,
    })
}

pub(super) fn collect<'a>(
    task: &Task<'_, 'a>,
    names: &Names<'a>,
    events: &[String],
    trace: &Trace,
) -> (Vec<Instance<'a>>, bool, bool) {
    let mut lines = vec![];
    for (id, rule) in task.scope.rules.iter().enumerate() {
        if rule.params.is_empty() {
            lines.push(Instance {
                formula: rule.statement.clone(),
                reason: format!("{}()", rule.name),
                observed: Value::Null,
                offer: id,
            });
        }
    }
    let mut fuel = 65536;
    // Instance fuel counts substituted nodes, but a long argument may
    // disappear from the body while still occurring in the citation.
    let mut text_budget = 4 * 1024 * 1024usize;
    let mut skipped = false;
    let mut limited = false;
    for (i, event) in events.iter().enumerate() {
        if !event.starts_with("requested ") {
            continue;
        }
        let step = trace.start("steps_instance", json!({"event":i}));
        if fuel == 0 {
            step.finish("limit", json!({"remaining_nodes":0}));
            limited = true;
            break;
        }
        if let Some(line) = requested(task, names, event, i, &mut fuel) {
            let bytes = line.reason.len() + line.observed.to_string().len();
            let Some(left) = text_budget.checked_sub(bytes) else {
                step.finish("limit", json!({"remaining_bytes":text_budget}));
                limited = true;
                break;
            };
            text_budget = left;
            step.finish("linked", line.observed.clone());
            lines.push(line);
        } else {
            skipped = true;
            limited |= fuel == 0;
            step.finish("skipped", json!({"remaining_nodes":fuel}));
        }
    }
    (lines, skipped, limited)
}
