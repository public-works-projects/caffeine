//! The answer editor: what the checker said about the document and, for an
//! open goal, what Z3 suggested. It renders replies and decides nothing.

mod discovery;
mod open;

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::Value;

use crate::{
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

impl Render for AnswerEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = cx.theme();
        let document = self.document.read(cx);
        let state = document.state();
        let (headline, color) = match state {
            CheckState::Pending => ("Checking…", theme.warning),
            CheckState::Answered(reply) if reply.checked => (reply.headline(), theme.success),
            CheckState::Answered(reply) => (reply.headline(), theme.danger),
            CheckState::Failed(_) => ("Checker unavailable", theme.danger),
        };
        let pane = div()
            .id("answer")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .flex()
            .flex_col()
            .gap_2()
            .p_2()
            .text_sm()
            .child(
                div()
                    .text_base()
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(color)
                    .child(headline),
            );
        match state {
            CheckState::Pending => pane.child(muted("Waiting for the Caffeine worker.", cx)),
            CheckState::Failed(message) => pane.child(message.clone()),
            CheckState::Answered(reply) => pane
                .children(details(reply, cx))
                .children(discovery::discovery(document.discovery(), cx)),
        }
    }
}

fn muted(text: impl Into<SharedString>, cx: &App) -> Div {
    div()
        .text_color(cx.theme().muted_foreground)
        .child(text.into())
}

fn details(reply: &Reply, cx: &App) -> Vec<Div> {
    let mono = cx.theme().mono_font_family.clone();
    // For a rejected text the summary repeats the diagnostic shown below.
    let mut rows = Vec::new();
    if reply.error.is_none() {
        rows.push(muted(reply.summary.clone(), cx));
    }
    for theorem in &reply.theorems {
        rows.push(
            div()
                .flex()
                .flex_col()
                .gap_1()
                .child(format!("theorem {}", theorem.name))
                .child(
                    div()
                        .font_family(mono.clone())
                        .text_xs()
                        .child(theorem.statement.clone()),
                ),
        );
    }
    if let Some(error) = &reply.error {
        rows.push(muted(
            format!("line {}, column {}", error.line, error.column),
            cx,
        ));
        rows.push(div().child(error.message.clone()));
        rows.extend(open::open_goal(error, cx));
    }
    rows
}
