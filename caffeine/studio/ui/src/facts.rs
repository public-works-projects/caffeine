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
        self.document.read(cx).name().clone()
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

/// The header strip: which goal, how many rows, and the reply's qualifiers.
fn strip(goal: &Diagnostic, notes: &mut Notes) {
    let mut line = format!("spec {}", goal.theorem.as_deref().unwrap_or_default());
    if let Some(case) = &goal.case {
        line.push_str(&format!(", case {case}"));
    }
    let Some(assignment) = &goal.assignment else {
        // Constraints may be retained with no assignment to show for them;
        // the diagnostic then says what the goal still needs.
        notes.push((line, Tone::Plain));
        notes.push(("No assignment to display.".to_owned(), Tone::Muted));
        notes.push((goal.message.clone(), Tone::Plain));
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
        match (goal, &answered) {
            (Some(goal), _) => strip(goal, &mut notes),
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
