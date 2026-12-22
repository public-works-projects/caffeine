//! The answer editor: the checker's verdict on the document and nothing
//! else. It is compact, for it usually lives in a short area.

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::Value;

use crate::{
    cases::{self, Notes, Tone},
    document::{CheckState, Document},
    editor::{Editor, EditorCtx},
    reply::{Reply, Theorem},
};

pub struct AnswerEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    _changes: Subscription,
}

impl Editor for AnswerEditor {
    const KIND: &'static str = "answer";
    const LABEL: &'static str = "Answer";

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

impl Focusable for AnswerEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

/// What the checker is doing now, when it has no verdict on this text.
fn waiting(state: &CheckState) -> Option<(String, Tone)> {
    match state {
        CheckState::Pending => Some(("Checking…".to_owned(), Tone::Muted)),
        CheckState::Failed(message) => {
            Some((format!("Checker unavailable: {message}"), Tone::Danger))
        }
        CheckState::Answered(_) => None,
    }
}

/// The verdict with its summary, or with the diagnostic and where it points.
fn verdict(reply: &Reply, notes: &mut Notes) {
    let tone = if reply.checked {
        Tone::Good
    } else {
        Tone::Danger
    };
    match &reply.error {
        None => {
            let mut line = format!("{} · {}", reply.headline(), reply.summary);
            match reply.warnings.len() {
                0 => {}
                1 => line.push_str(" · 1 warning"),
                count => line.push_str(&format!(" · {count} warnings")),
            }
            notes.push((line, tone));
        }
        Some(error) => {
            let at = format!("line {}, column {}", error.line, error.column);
            notes.push((format!("{} · {at}", reply.headline()), tone));
            notes.push((error.message.clone(), Tone::Plain));
        }
    }
}

/// The warnings as a section of their own, then what the text assumes and
/// what it leaves unfinished. None of them changes the verdict.
fn remarks(reply: &Reply, notes: &mut Notes) {
    if !reply.warnings.is_empty() {
        let heading = format!("Warnings ({})", reply.warnings.len());
        notes.push((heading, Tone::Warning));
        let warnings = reply.warnings.iter();
        notes.extend(warnings.map(|warning| (format!("  {warning}"), Tone::Warning)));
    }
    let lists = [
        ("Assumptions (postulates", &reply.postulates),
        ("Unfinished (todo", &reply.todo),
    ];
    for (heading, names) in lists {
        if !names.is_empty() {
            let line = format!("{heading}, {}): {}", names.len(), names.join(", "));
            notes.push((line, Tone::Plain));
        }
    }
}

/// What one theorem rests on, to set after its statement.
fn rests_on(theorem: &Theorem) -> Option<String> {
    let mut parts = Vec::new();
    if !theorem.postulates.is_empty() {
        parts.push(format!("assumes {}", theorem.postulates.join(", ")));
    }
    if !theorem.todo.is_empty() {
        parts.push(format!("unfinished {}", theorem.todo.join(", ")));
    }
    (!parts.is_empty()).then(|| parts.join(" · "))
}

impl Render for AnswerEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let document = self.document.read(cx);
        let answered = document.answered();
        let mut notes: Notes = waiting(document.state()).into_iter().collect();
        if let Some(answered) = &answered {
            if answered.stale {
                notes.push(("stale: from an older text".to_owned(), Tone::Warning));
            }
            verdict(answered.reply, &mut notes);
            remarks(answered.reply, &mut notes);
        }
        let (mono, dim) = (
            cx.theme().mono_font_family.clone(),
            cx.theme().muted_foreground,
        );
        let theorems = answered
            .iter()
            .flat_map(|answered| &answered.reply.theorems);
        let theorems = theorems.map(|theorem| {
            let statement = div()
                .font_family(mono.clone())
                .child(theorem.statement.clone());
            (div().flex().flex_wrap().gap_x_2())
                .child(format!("theorem {}", theorem.name))
                .child(statement)
                .children(rests_on(theorem).map(|rests| div().text_color(dim).child(rests)))
        });
        let stale = answered.as_ref().is_some_and(|answered| answered.stale);
        div()
            .id("answer")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .when(stale, |pane| pane.opacity(0.5))
            .child(cases::block(notes, cx).border_b_0())
            .child(div().flex().flex_col().px_2().children(theorems))
    }
}
