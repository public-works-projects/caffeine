use super::{Line, Outcome, Result, Work, equality::Pool};
use crate::trace::Trace;
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) struct Proof<'a> {
    pub known: BTreeSet<String>,
    pub work: Work,
    pub(super) made: Vec<Line>,
    trace: &'a Trace,
}

impl<'a> Proof<'a> {
    pub fn new(known: BTreeSet<String>, trace: &'a Trace) -> Self {
        Self {
            known,
            work: Work(1_048_576),
            made: vec![],
            trace,
        }
    }

    pub fn refl(&mut self, formula: String) -> Result<()> {
        self.equality(formula, "refl", "refl".into(), vec![])
    }

    pub fn replace(&mut self, formula: String, prior: String, reason: String) -> Result<()> {
        self.equality(formula, "substitution", reason.clone(), vec![prior, reason])
    }

    fn equality(
        &mut self,
        formula: String,
        kind: &'static str,
        reason: String,
        premises: Vec<String>,
    ) -> Result<()> {
        self.work.spend(
            formula.len() + reason.len() + premises.iter().map(String::len).sum::<usize>(),
        )?;
        if !self.known.insert(formula.clone()) {
            return Ok(());
        }
        let reason = format!("by {reason}");
        let step = self.trace.start("steps_equality", json!({"kind":kind}));
        step.finish("derived", json!({"formula":formula,"premises":premises}));
        self.made.push(Line {
            text: format!("{formula} {reason}"),
            reason: Some(reason),
            observed: Value::Null,
            offer: None,
            kind,
            formula,
            premises,
        });
        Ok(())
    }

    fn apply(&mut self, line: Line, deferred: &mut Vec<Line>) {
        if self.known.contains(&line.formula) {
            return;
        }
        let step = self.trace.start(
            "steps_apply",
            json!({"event":line.observed["event"],"kind":line.kind}),
        );
        if let Some(p) = line.premises.iter().find(|p| !self.known.contains(*p)) {
            step.finish("deferred", json!({"missing":p}));
            deferred.push(line);
        } else {
            step.finish("derived", json!({"premises":line.premises}));
            self.known.insert(line.formula.clone());
            self.made.push(line);
        }
    }

    // [PooleMackworth2023] Artificial Intelligence, 3e, §5.3 Fig. 5.3.
    // Saturate exact applications first. At a stall, ask for the goal and
    // the first missing input of each application modulo ground equality.
    pub fn derive(
        mut self,
        mut todo: Vec<Line>,
        pool: &Pool,
        goal: &str,
        not_offered: &[&str],
        finish: impl FnOnce(&Self) -> Option<Line>,
    ) -> Result<Outcome> {
        let mut visits = 65536usize;
        while !self.known.contains(goal) {
            let mut deferred = vec![];
            let before = self.made.len();
            for line in todo {
                visits = visits
                    .checked_sub(1)
                    .ok_or("The writer reached its rule application limit")?;
                self.apply(line, &mut deferred);
                if self.known.contains(goal) {
                    break;
                }
            }
            todo = deferred;
            if before == self.made.len() {
                let mut wanted = vec![];
                for line in &todo {
                    if let Some(p) = line.premises.iter().find(|p| !self.known.contains(*p)) {
                        wanted.push(p.as_str());
                    }
                }
                // A nested explanation may reach the exact goal before a later
                // sibling exhausts work. Its producers are already in order.
                let result = pool.extend(&mut self, goal, &wanted);
                if self.known.contains(goal) {
                    break;
                }
                result?;
                if before == self.made.len() {
                    // Exhaust ordinary forward and equality search first.
                    if let Some(line) = finish(&self) {
                        self.apply(line, &mut vec![]);
                        if self.known.contains(goal) {
                            return Ok(Outcome::Solved(self.select(goal)));
                        }
                    }
                    let mut reason = self.blocked(goal, &todo);
                    if !not_offered.is_empty() {
                        reason.push_str(" No proof found with the offered rules. Not offered: ");
                        reason.push_str(&not_offered[..not_offered.len().min(8)].join(", "));
                        if not_offered.len() > 8 {
                            reason.push_str(&format!(" and {} more", not_offered.len() - 8));
                        }
                        reason.push('.');
                    }
                    return Ok(Outcome::Blocked(reason));
                }
            }
        }
        Ok(Outcome::Solved(self.select(goal)))
    }

    fn blocked(&self, goal: &str, todo: &[Line]) -> String {
        let mut message = format!("Still need {goal}.");
        if let Some((line, p)) = todo
            .iter()
            .find(|l| l.formula == goal)
            .or(todo.first())
            .and_then(|l| {
                l.premises
                    .iter()
                    .find(|p| !self.known.contains(*p))
                    .map(|p| (l, p))
            })
        {
            if line.kind == "structural" {
                return format!("{message} Missing support for {p}.");
            }
            let rule = line
                .reason
                .as_deref()
                .unwrap_or_default()
                .trim_start_matches("by ");
            message.push_str(&format!(" One blocked step is {rule}, which needs {p}."));
        } else if goal.contains(" = ") && !goal.contains(" implies ") {
            message.push_str(
                " The available equations and rule instances do not connect the two sides.",
            );
        } else {
            message.push_str(" No available rule instance or equality step produced it.");
        }
        message
    }

    fn select(self, goal: &str) -> Vec<Line> {
        let mut need = BTreeSet::from([goal.to_owned()]);
        let mut selected = vec![];
        for line in self.made.into_iter().rev() {
            if need.remove(&line.formula) {
                need.extend(line.premises.iter().cloned());
                if line.kind != "structural" {
                    selected.push(line);
                }
            }
        }
        selected.reverse();
        selected
    }
}
