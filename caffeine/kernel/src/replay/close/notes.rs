//! User-facing evidence about the inputs to the ground checker.
use super::{Context, Instance};
use crate::Names;
use crate::core::{Locals, Term};
use crate::syntax::Use;
use std::fmt::Write;

pub(super) fn goal_blocker(goal: &Term, complete: bool) -> Option<String> {
    match (complete, goal.has_quantifier()) {
        (true, false) => None,
        (true, true) => Some(quantified_goal(goal).into()),
        (false, false) => Some("missing close".into()),
        (false, true) => Some(format!("missing close. {}", quantified_goal(goal))),
    }
}

fn quantified_goal(goal: &Term) -> &'static str {
    if goal.as_forall().is_some() {
        "The goal contains a quantifier. To check an outer forall, introduce its binder as a theorem parameter and show its body."
    } else {
        "The goal contains a quantifier. Close checks ground goals."
    }
}

impl Context<'_> {
    fn omitted(&self) -> impl Iterator<Item = (&str, &Term)> {
        self.proofs.iter().filter_map(|(label, formula)| {
            formula
                .has_quantifier()
                .then_some((label.as_str(), formula))
        })
    }

    pub(super) fn explain_open(&self, mut reason: String) -> String {
        let mut omitted = self.omitted();
        for (label, formula) in omitted.by_ref().take(3) {
            reason.push_str("\n  ");
            reason.push_str(&skip_reason(label, formula));
        }
        let additional = omitted.count();
        if additional > 0 {
            write!(
                reason,
                "\n  The ground check skips {additional} more quantified premises."
            )
            .expect("write to string");
        }
        reason
    }

    pub(super) fn omitted_notes(&self, reserved: &Names) -> Vec<String> {
        let mut notes = BoundedLines::default();
        for (label, formula) in self.omitted() {
            notes.push(|| {
                format!(
                    "{label}: {}\n  {}",
                    formula.display_in(reserved),
                    skip_reason(label, formula)
                )
            });
        }
        notes.entries
    }
}

fn skip_reason(label: &str, formula: &Term) -> String {
    let reason = format!("The ground check skips {label} because it contains a quantifier.");
    if let Some(conjunct) = ground_conjunct(formula) {
        format!(
            "{reason} Split the conjunction into separate premise lines, keeping {conjunct} and the other conjuncts."
        )
    } else if formula.as_forall().is_some() && !label.starts_with('$') {
        format!("{reason} Add an instance with `use {label}(...)` if needed.")
    } else {
        reason
    }
}

fn ground_conjunct(formula: &Term) -> Option<&Term> {
    // The parser encodes A and B as not (not A or not B).
    let (left, right) = formula.as_negation()?.as_or()?;
    let terms = [left.as_negation()?, right.as_negation()?];
    terms.into_iter().find_map(|term| {
        if term.has_quantifier() {
            ground_conjunct(term)
        } else {
            Some(term)
        }
    })
}

#[derive(Default)]
pub(super) struct Notes {
    effects: BoundedLines,
}

impl Notes {
    pub(super) fn observe(
        &mut self,
        item: &Use,
        instance: &Instance,
        scope: &Locals,
        reserved: &Names,
    ) {
        self.effects
            .push(|| use_effect(item, instance, scope, reserved));
    }

    pub(super) fn arithmetic(
        &mut self,
        step: &crate::syntax::ArithmeticStep,
        value: &Term,
        private: bool,
        reserved: &Names,
    ) {
        let scope = if private {
            "local to this refutation"
        } else {
            "established here"
        };
        self.effects.push(|| {
            format!(
                "arith {} · {scope}\n  {}",
                step.name,
                value.display_in(reserved)
            )
        });
    }

    pub(super) fn statement(&mut self, value: &Term, reserved: &Names) {
        self.effects
            .push(|| format!("close {} · established here", value.display_in(reserved)));
    }

    pub(super) fn finish(self) -> Vec<String> {
        self.effects.entries
    }
}

fn use_effect(item: &Use, instance: &Instance, scope: &Locals, reserved: &Names) -> String {
    let mut lines = vec![format!("use {}", item.name)];
    let line = &mut lines[0];
    if !instance.arguments.is_empty() {
        let args = instance
            .arguments
            .iter()
            .map(|arg| arg.display_in(reserved).to_string())
            .collect::<Vec<_>>()
            .join(", ");
        write!(line, "({args})").expect("write to string");
    }
    if !item.witnesses.is_empty() {
        write!(line, " with {}", item.witnesses.join(", ")).expect("write to string");
        lines.extend(item.witnesses.iter().map(|name| {
            format!(
                "  Fresh constant {name}: {} (in scope after this line in this proof body)",
                scope[name]
            )
        }));
    }
    lines.extend(
        instance
            .facts
            .iter()
            .map(|fact| format!("  Ground fact {}", fact.display_in(reserved))),
    );
    lines.join("\n")
}

#[derive(Default)]
struct BoundedLines {
    entries: Vec<String>,
    bytes: usize,
}

impl BoundedLines {
    fn push(&mut self, entry: impl FnOnce() -> String) {
        const MAX_BYTES: usize = 4 * 1024 * 1024;
        if self.bytes >= MAX_BYTES {
            return;
        }
        let entry = entry();
        self.bytes += entry.len();
        if self.bytes > MAX_BYTES {
            self.entries
                .push("more detail omitted at display limit".into());
        } else {
            self.entries.push(entry);
        }
    }
}
