//! The preprocessing editor: the assertions as Z3 held them at each stage
//! of a call. The Steps checker asks nothing of Z3 and its writer's reply
//! has no stages, so the view says so.

use gpui_kit::*;
use serde_json::Value;

use crate::{
    cases,
    document::Document,
    editor::{Editor, EditorCtx},
};

pub struct PreprocessingEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    _changes: Subscription,
}

impl Editor for PreprocessingEditor {
    const KIND: &'static str = "preprocessing";
    const LABEL: &'static str = "Preprocessing";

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

impl Focusable for PreprocessingEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

impl Render for PreprocessingEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        cases::no_stages(&self.focus, self.document.read(cx), cx)
    }
}
