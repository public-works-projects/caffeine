//! The suggestions editor: the lines the Steps writer proposes for a proof
//! that is still open, and one button that inserts them when Steps checked
//! the text with them.

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::Value;

mod steps;

use crate::{
    cases,
    document::Document,
    editor::{Editor, EditorCtx},
    suggestion::Case,
};

pub struct SuggestionsEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    _changes: Subscription,
}

impl Editor for SuggestionsEditor {
    const KIND: &'static str = "suggestions";
    const LABEL: &'static str = "Suggestions";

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
        cases::written_subject(self.document.read(cx))
    }
}

impl Focusable for SuggestionsEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

/// What the proposal did not use: permissions it did not need.
pub(super) fn leftovers(case: &Case, cx: &App) -> Div {
    let theme = cx.theme();
    let unused = case.unused_allows.iter().flatten();
    let unused: Vec<String> = unused
        .map(|allow| format!("allow {} (line {})", allow.name, allow.line))
        .collect();
    let permissions = (!unused.is_empty()).then(|| {
        let text = format!(
            "Unused permissions ({}): {}",
            unused.len(),
            unused.join(", ")
        );
        div().text_color(theme.warning).child(text)
    });
    (div().flex().flex_col().text_color(theme.muted_foreground)).children(permissions)
}

impl Render for SuggestionsEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        self.stepped(cx)
    }
}
