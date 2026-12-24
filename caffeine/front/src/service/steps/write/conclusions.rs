//! Additional readings of typed instances. Every premise is a real search
//! dependency, including both inputs to a replacement or contradiction.
use super::{Formula, Instance, Line, Proof, Task, structural::key};
use serde_json::Value;
use std::collections::BTreeSet;

impl Line {
    pub(super) fn inference(
        goal: &Formula,
        reason: String,
        premises: Vec<String>,
        kind: &'static str,
    ) -> Self {
        let reason = format!("by {reason}");
        Self {
            text: format!("{goal} {reason}"),
            offer: None,
            observed: Value::Null,
            reason: Some(reason),
            kind,
            formula: key(goal),
            premises,
        }
    }
}

impl Instance<'_> {
    pub(super) fn cite(&self, goal: &Formula, premises: Vec<String>) -> Line {
        let kind = if self.observed.is_null() {
            "ground_rule"
        } else {
            "application"
        };
        let mut line = Line::inference(goal, self.reason.clone(), premises, kind);
        line.offer = Some(self.offer);
        line.observed = self.observed.clone();
        line
    }
}

// Only at a forward fixed point. A possible last line cannot displace a
// forward proof or consume its storage budget.
pub(super) fn finish<'a>(
    task: &Task<'_, 'a>,
    rules: &[Instance<'a>],
    proof: &Proof,
) -> Option<Line> {
    let goal = task.goal;
    // R-STEPS-21. [Tinelli2022Propositional] Read A → B as ¬A ∨ B.
    if let Formula::Not(denied) = goal {
        for rule in rules {
            if let Formula::Implies(head, tail) = &rule.formula
                && head == denied
            {
                let need = key(&Formula::Not(tail.clone()));
                if proof.known.contains(&need) {
                    return Some(rule.cite(goal, vec![need]));
                }
            }
        }
    }
    let mut inputs: Vec<_> = task
        .facts
        .iter()
        .chain(task.opening.into_iter().flat_map(Formula::parts))
        .collect();
    // The saturation key ignores conjunction grouping. Replacement needs
    // the actual written occurrence, never an alternative skipped by apply.
    let written: BTreeSet<_> = proof
        .made
        .iter()
        .filter_map(|line| {
            line.text
                .strip_suffix(line.reason.as_deref()?)?
                .strip_suffix(' ')
        })
        .collect();
    let locals = task
        .facts
        .iter()
        .filter(|f| matches!(f, Formula::Implies(..)));
    for mut f in rules.iter().map(|r| &r.formula).chain(locals) {
        while let Formula::Implies(_, tail) = f {
            f = tail;
        }
        if written.contains(f.to_string().as_str()) {
            inputs.extend(f.parts());
        }
    }
    if matches!(goal, Formula::False) {
        for neg in &inputs {
            if let Formula::Not(p) = neg
                && proof.known.contains(&key(p))
            {
                return Some(Line::inference(
                    goal,
                    format!("lnc({p})"),
                    vec![key(p), key(neg)],
                    "clash",
                ));
            }
        }
    }
    replacement(&inputs, goal)
}

// R-STEPS-17. [Tinelli2022Propositional], slide 22. Bound even unsuccessful
// comparisons, accounting for the sizes of the candidate trees.
fn replacement(inputs: &[&Formula], goal: &Formula) -> Option<Line> {
    let mut budget = 4 * 1024 * 1024usize;
    let goal_size = goal.to_string().len();
    for eq in inputs.iter().filter(|f| matches!(f, Formula::Iff(..))) {
        let base = goal_size + eq.to_string().len();
        for before in inputs {
            budget = budget.checked_sub(base + before.to_string().len())?;
            if eq != before && eq.rewrites(before, goal) {
                return Some(Line::inference(
                    goal,
                    eq.to_string(),
                    vec![key(before), key(eq)],
                    "equivalence",
                ));
            }
        }
    }
    None
}
