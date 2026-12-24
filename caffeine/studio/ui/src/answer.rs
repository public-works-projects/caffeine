//! The answer editor: the checker's verdict on the document and nothing
//! else. It is compact, for it usually lives in a short area.

mod steps;

pub use steps::waiting as steps_waiting;

use gpui_kit::{prelude::*, *};
use serde_json::Value;

use crate::{
    document::Document,
    editor::{Editor, EditorCtx},
    icons::{self, Kind},
    reply::Form,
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
        self.document.read(cx).title()
    }
}

impl Focusable for AnswerEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

/// A row that starts with its kind's icon. Each list of rows has a name
/// of its own, so that no two rows beside one another are called the same.
fn row(id: (&'static str, usize), kind: Kind) -> Stateful<Div> {
    (div().id(id).flex().flex_wrap().gap_x_2()).child(icons::icon("kind", kind))
}

/// A row of what is assumed or left unfinished. Postulates of either form
/// have the one icon, which says on request how they were written.
fn rest(id: (&'static str, usize), kind: Kind, form: Option<Form>) -> Stateful<Div> {
    let icon = match form {
        Some(form) => icons::named("kind", kind, form.written()),
        None => icons::icon("kind", kind),
    };
    (div().id(id).flex().flex_wrap().gap_x_2()).child(icon)
}

impl Render for AnswerEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        self.stepped(cx)
    }
}
