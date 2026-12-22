//! The facts editor: for an open goal, the ground constraints the kernel
//! retained. They are what it kept, not a counterexample to the source.

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::Value;

use crate::{
    cases::{self, Notes, Tone},
    document::{CheckState, Document},
    editor::{Editor, EditorCtx},
    reply::{Assignment, Diagnostic, Reply},
};

pub struct FactsEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    _changes: Subscription,
}

impl Editor for FactsEditor {
    const KIND: &'static str = "facts";
    const LABEL: &'static str = "Open goal facts";

    fn build(ctx: &EditorCtx, _: &Value, _: &mut Window, cx: &mut Context<Self>) -> Self {
        Self {
            document: ctx.document.clone(),
            focus: cx.focus_handle(),
            _changes: cx.observe(&ctx.document, |_, _, cx| cx.notify()),
        }
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).title()
    }

    fn subject(&self, cx: &App) -> Option<SharedString> {
        cases::subject(self.document.read(cx))
    }
}

impl Focusable for FactsEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

/// The diagnostic of an open goal, which is the one that names a theorem.
fn open_goal(reply: &Reply) -> Option<&Diagnostic> {
    reply.error.as_ref().filter(|error| error.theorem.is_some())
}

/// Said when the one open goal the checker reports is not in the focus.
fn away(goal: &Diagnostic, focus: &str) -> (String, Tone) {
    let mut place = format!("spec {}", goal.theorem.as_deref().unwrap_or_default());
    if let Some(case) = &goal.case {
        place.push_str(&format!(", case {case}"));
    }
    let line = format!("No open goal is reported in {focus}. The reported one is in {place}.");
    (line, Tone::Muted)
}

/// The header strip: which goal, how many rows, and the reply's qualifiers.
fn strip(goal: &Diagnostic, notes: &mut Notes) {
    let mut line = format!("spec {}", goal.theorem.as_deref().unwrap_or_default());
    if let Some(case) = &goal.case {
        line.push_str(&format!(", case {case}"));
    }
    let Some(assignment) = &goal.assignment else {
        // Constraints may be retained with no assignment to show for them.
        // What the goal still needs is the answer editor's to say.
        notes.push((line, Tone::Plain));
        notes.push(("No assignment to display.".to_owned(), Tone::Muted));
        return;
    };
    line.push_str(&format!(" · rows {}", assignment.values.len()));
    if assignment.partial_datatypes {
        line.push_str(" · datatypes partial");
    }
    if assignment.truncated {
        line.push_str(" · truncated");
    }
    notes.push((line, Tone::Plain));
    let caveat = "Retained ground constraints, not a counterexample to the source.";
    notes.push((caveat.to_owned(), Tone::Muted));
}

/// Two tight columns: the rendered term and its Boolean value.
fn table(assignment: &Assignment, cx: &App) -> Div {
    let theme = cx.theme();
    let rows = assignment.values.iter().map(|item| {
        let (value, color) = match item.value {
            true => ("true", theme.success),
            false => ("false", theme.danger),
        };
        div()
            .flex()
            .gap_3()
            .child(div().flex_1().min_w_0().child(item.term.clone()))
            .child(div().flex_none().text_color(color).child(value))
    });
    div()
        .flex()
        .flex_col()
        .px_2()
        .py_1()
        .font_family(theme.mono_font_family.clone())
        .children(rows)
}

impl Render for FactsEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let document = self.document.read(cx);
        let answered = document.answered();
        let mut notes = Notes::new();
        match document.state() {
            CheckState::Pending => notes.push(("Checking…".to_owned(), Tone::Muted)),
            CheckState::Failed(message) => {
                notes.push((format!("Checker unavailable: {message}"), Tone::Danger));
            }
            CheckState::Answered(_) => {}
        }
        if answered.as_ref().is_some_and(|answered| answered.stale) {
            notes.push(("stale: from an older text".to_owned(), Tone::Warning));
        }
        let goal = answered
            .as_ref()
            .and_then(|answered| open_goal(answered.reply));
        // A goal outside the focus is said to be elsewhere, not shown.
        let elsewhere = goal.zip(document.focus()).filter(|(goal, focus)| {
            !focus.holds(
                goal.theorem.as_deref().unwrap_or_default(),
                goal.case.as_deref(),
            )
        });
        let goal = goal.filter(|_| elsewhere.is_none());
        match (goal, &answered) {
            (Some(goal), _) => strip(goal, &mut notes),
            (None, Some(_)) if elsewhere.is_some() => {
                notes.extend(elsewhere.map(|(goal, focus)| away(goal, &focus.label())));
            }
            (None, Some(_)) => notes.push(("No open goal.".to_owned(), Tone::Muted)),
            (None, None) => {}
        }
        let assignment = goal.and_then(|goal| goal.assignment.as_ref());
        let stale = answered.is_some_and(|answered| answered.stale);
        div()
            .id("facts")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .child(cases::block(notes, cx))
            .children(
                assignment.map(|assignment| {
                    table(assignment, cx).when(stale, |table| table.opacity(0.5))
                }),
            )
    }
}
