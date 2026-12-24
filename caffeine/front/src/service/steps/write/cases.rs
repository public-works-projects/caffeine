//! Bounded ground case search. Try actual disjunctions first, then split
//! on a guard. A proof of false in one child eliminates only that child.
//! [Pfenning2023NaturalDeduction] §5, [Lovas2009Classical] L7.2–3.
use super::{Formula, Instance, Line, Outcome, Result, Task, Trace, flat};
use serde_json::json;
use std::collections::BTreeSet;

struct Split<'p, 'a> {
    left: &'p Formula<'a>,
    right: Formula<'a>,
    source: Option<&'p Instance<'a>>,
}

enum Arm {
    Goal(Vec<Line>),
    Refuted(Vec<Line>),
}

pub(super) fn plan<'a>(
    task: &Task<'_, 'a>,
    rules: &[Instance<'a>],
    trace: &Trace,
) -> Result<Option<Vec<Line>>> {
    // This pass needs direct children of the root. Do not turn a local
    // fact or the outer condition of an implication into a global premise.
    if !task.facts.is_empty() || task.opening.is_some() {
        return Ok(None);
    }
    let covers = rules.iter().filter_map(|rule| {
        if let Formula::Or(parts) = &rule.formula
            && let [left, right] = parts.as_slice()
        {
            Some(Split {
                left,
                right: right.clone(),
                source: Some(rule),
            })
        } else {
            None
        }
    });
    let pivots = rules.iter().filter_map(|rule| {
        let Formula::Implies(head, _) = &rule.formula else {
            return None;
        };
        let left = match head.as_ref() {
            Formula::Not(inner) => inner.as_ref(),
            f => f,
        };
        Some(Split {
            left,
            right: Formula::Not(Box::new(left.clone())),
            source: None,
        })
    });
    let mut tried = BTreeSet::new();
    for split in covers.chain(pivots) {
        if !tried.insert((split.left.to_string(), split.right.to_string())) {
            continue;
        }
        if tried.len() > 8 {
            return Err("The writer reached its ground split limit".into());
        }
        let step = trace.start(
            "steps_cases",
            json!({"left":split.left.to_string(),
            "right":split.right.to_string(),"cover":split.source.is_some()}),
        );
        let plan = split.solve(task, rules, trace);
        match plan {
            Ok(Some(lines)) => {
                step.finish("derived", json!({"lines":lines.len()}));
                return Ok(Some(lines));
            }
            Ok(None) => step.finish("open", json!({})),
            Err(why) => {
                step.finish("limit", json!({"reason":why}));
                return Err(why);
            }
        }
    }
    Ok(None)
}

fn arm<'a>(
    task: &Task<'_, 'a>,
    head: &Formula<'a>,
    rules: &[Instance<'a>],
    trace: &Trace,
) -> Result<Option<Arm>> {
    let branch = Task {
        opening: Some(head),
        ..*task
    };
    if let Outcome::Solved(lines) = flat(&branch, rules, trace)? {
        return Ok(Some(Arm::Goal(lines)));
    }
    if !matches!(task.goal, Formula::False)
        && let Outcome::Solved(lines) = flat(
            &Task {
                goal: &Formula::False,
                ..branch
            },
            rules,
            trace,
        )?
    {
        return Ok(Some(Arm::Refuted(lines)));
    }
    Ok(None)
}

impl<'a> Split<'_, 'a> {
    // R-STEPS-21/22. For A ∨ B ⊢ A ∨ C, prove C from B under ¬A.
    // The checked disjunction supplies ¬A → B. Close discharges ¬A.
    fn shared(
        &self,
        task: &Task<'_, 'a>,
        rules: &[Instance<'a>],
        trace: &Trace,
    ) -> Result<Option<Vec<Line>>> {
        let (Some(source), Formula::Or(parts)) = (self.source, task.goal) else {
            return Ok(None);
        };
        let [first, second] = parts.as_slice() else {
            return Ok(None);
        };
        for (shared, other) in [(self.left, &self.right), (&self.right, self.left)] {
            let goal = if shared == first {
                second
            } else if shared == second {
                first
            } else {
                continue;
            };
            let head = Formula::Not(Box::new(shared.clone()));
            if shared.atom().is_none() || source.formula.lem_pivot().is_some() {
                continue;
            }
            let branch = Task {
                goal,
                opening: Some(other),
                ..*task
            };
            if let Outcome::Solved(body) = flat(&branch, rules, trace)? {
                let rule = Formula::Implies(Box::new(head.clone()), Box::new(other.clone()));
                let mut lines = vec![
                    source.cite(&rule, vec![]),
                    Line::framing("assume", head.to_string()),
                ];
                lines.extend(body);
                return Ok(Some(lines));
            }
        }
        Ok(None)
    }

    fn solve(
        &self,
        task: &Task<'_, 'a>,
        rules: &[Instance<'a>],
        trace: &Trace,
    ) -> Result<Option<Vec<Line>>> {
        if let Some(lines) = self.shared(task, rules, trace)? {
            return Ok(Some(lines));
        }
        let Some(left) = arm(task, self.left, rules, trace)? else {
            return Ok(None);
        };
        let Some(right) = arm(task, &self.right, rules, trace)? else {
            return Ok(None);
        };
        let mut lines = vec![];
        let reason = if let Some(rule) = self.source {
            lines.push(rule.cite(&rule.formula, vec![]));
            rule.formula.to_string()
        } else {
            format!("lem({})", self.left)
        };
        let mut heads = vec![];
        let mut body = vec![];
        let (goal, mut support, kind, after) = match (left, right) {
            (Arm::Goal(l), Arm::Goal(r)) => {
                if !open(self.left, l, rules, &mut lines, &mut heads, &mut body)
                    || !open(&self.right, r, rules, &mut lines, &mut heads, &mut body)
                {
                    return Ok(None);
                }
                (
                    task.goal,
                    vec![
                        conditional(self.left, task.goal),
                        conditional(&self.right, task.goal),
                    ],
                    "cover",
                    vec![],
                )
            }
            (Arm::Refuted(_), Arm::Refuted(_)) => return Ok(None),
            pair => {
                // R-STEPS-22. Discharge the actual refutation, then
                // materialize the remaining alternative in the parent.
                let (reject, dead, keep, live) = match pair {
                    (Arm::Refuted(d), Arm::Goal(l)) => (self.left, d, &self.right, l),
                    (Arm::Goal(l), Arm::Refuted(d)) => (&self.right, d, self.left, l),
                    _ => unreachable!(),
                };
                if !open(reject, dead, rules, &mut lines, &mut heads, &mut body) {
                    return Ok(None);
                }
                (
                    keep,
                    vec![conditional(reject, &Formula::False)],
                    "residual",
                    live,
                )
            }
        };
        if self.source.is_some() {
            support.insert(0, reason.clone());
        }
        lines.extend(heads);
        lines.extend(body);
        lines.push(Line::inference(goal, reason, support, kind));
        lines.extend(after);
        Ok(Some(lines))
    }
}

fn conditional<'a>(head: &Formula<'a>, body: &Formula<'a>) -> String {
    Formula::Implies(Box::new(head.clone()), Box::new(body.clone())).to_string()
}

// An explicitly stated implication licenses its opening and already gives
// the consequent there. Retain the original instance provenance on that
// citation. Discard a split that lacks a supporting rule.
fn open(
    head: &Formula,
    lines: Vec<Line>,
    rules: &[Instance],
    before: &mut Vec<Line>,
    heads: &mut Vec<Line>,
    body: &mut Vec<Line>,
) -> bool {
    let mut licensed = false;
    for line in lines {
        if let Some(id) = line.offer
            && let Some(rule) = rules
                .iter()
                .find(|r| r.offer == id && r.observed == line.observed)
            && let Formula::Implies(h, tail) = &rule.formula
            && h.as_ref() == head
            && rule.formula.lem_pivot().is_none()
            && line.text == format!("{tail} by {}", rule.reason)
        {
            before.push(rule.cite(&rule.formula, vec![]));
            licensed = true;
        } else {
            body.push(line);
        }
    }
    if licensed {
        heads.push(Line::framing("assume", head.to_string()));
    }
    licensed
}
