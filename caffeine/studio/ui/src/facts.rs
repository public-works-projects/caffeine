//! The facts editor: what is in scope where the source cursor is, as
//! Caffeine reports it for that cursor.

mod steps;
mod tree;

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::Value;

use crate::{
    cases,
    document::Document,
    editor::{Editor, EditorCtx},
};

/// A row's name: its list's, and its place in the list.
type Key = (&'static str, usize);

pub struct FactsEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    /// The row the pointer is over, by the name of its list and its place
    /// in it.
    over: Option<Key>,
    _changes: Subscription,
}

impl Editor for FactsEditor {
    const KIND: &'static str = "facts";
    const LABEL: &'static str = "Facts here";

    fn build(ctx: &EditorCtx, _: &Value, _: &mut Window, cx: &mut Context<Self>) -> Self {
        Self {
            document: ctx.document.clone(),
            focus: cx.focus_handle(),
            over: None,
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

impl FactsEditor {
    /// A headed list of rows.
    fn section(&self, heading: String, rows: Vec<Stateful<Div>>, cx: &App) -> Div {
        let theme = cx.theme();
        div()
            .flex()
            .flex_col()
            .px_2()
            .py_1()
            .border_b_1()
            .border_color(theme.border)
            .child(div().text_color(theme.muted_foreground).child(heading))
            .children(rows)
    }
}

impl Render for FactsEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        self.stepped(cx)
    }
}
