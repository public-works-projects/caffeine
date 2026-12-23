//! A read-only text view in the kit's code editor: line numbers, selection,
//! copying and scrolling, but no edits. Caffeine text is highlighted by the
//! same worker tokens as the source; other text is shown plain.

use std::rc::Rc;

use gpui_kit::{
    component::input::{Editor as CodeEditor, EditorState},
    prelude::*,
    *,
};

use crate::{document::Document, module::Module, tokens};

pub struct Readout {
    /// Asks the worker for tokens of whatever text it holds.
    caffeine: Entity<EditorState>,
    plain: Entity<EditorState>,
    highlighted: bool,
    text: SharedString,
}

impl Readout {
    /// With a `document`, the text is coloured as that document's
    /// checker reads it; without one, as the language does.
    pub fn new(
        checker: Option<Rc<Module>>,
        document: Option<Entity<Document>>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let caffeine = cx.new(|cx| {
            let mut input = EditorState::new(window, cx).folding(false);
            if let Some(checker) = checker {
                tokens::install(&mut input, checker, document, cx);
            }
            input
        });
        let plain = cx.new(|cx| EditorState::new(window, cx).folding(false));
        Self {
            caffeine,
            plain,
            highlighted: true,
            text: SharedString::default(),
        }
    }

    /// Show `text`, as Caffeine when `highlighted`. Showing what is already
    /// shown keeps the scroll position and the selection.
    pub fn show(
        &mut self,
        text: &str,
        highlighted: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.highlighted == highlighted && self.text.as_ref() == text {
            return;
        }
        self.highlighted = highlighted;
        self.text = SharedString::new(text);
        let text = self.text.clone();
        self.shown()
            .update(cx, |input, cx| input.set_value(text, window, cx));
        cx.notify();
    }

    fn shown(&self) -> &Entity<EditorState> {
        match self.highlighted {
            true => &self.caffeine,
            false => &self.plain,
        }
    }
}

impl Focusable for Readout {
    fn focus_handle(&self, cx: &App) -> FocusHandle {
        self.shown().focus_handle(cx)
    }
}

impl Render for Readout {
    fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
        CodeEditor::new(self.shown())
            .h_full()
            .appearance(false)
            .bordered(false)
            .readonly(true)
    }
}
