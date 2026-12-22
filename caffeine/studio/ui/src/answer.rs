//! The answer editor: the checker's verdict on the document and nothing
//! else. It is compact, for it usually lives in a short area.

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::Value;

use crate::{
    cases::{self, Notes, Tone},
    document::{CheckState, Document},
    editor::{Editor, EditorCtx},
    reply::Reply,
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
        None => notes.push((format!("{} · {}", reply.headline(), reply.summary), tone)),
        Some(error) => {
            let at = format!("line {}, column {}", error.line, error.column);
            notes.push((format!("{} · {at}", reply.headline()), tone));
            notes.push((error.message.clone(), Tone::Plain));
        }
    }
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
        }
        let mono = cx.theme().mono_font_family.clone();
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
