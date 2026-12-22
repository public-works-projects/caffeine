//! The source editor: an editable view onto the document's text.
//!
//! Each view has its own kit editor state, so its own caret, selection,
//! scroll position and undo history. The text itself is the document's: a
//! change here is pushed to the document, and a change made elsewhere is
//! pulled in as one replacement of the part that differs.

use std::ops::Range;

use gpui_kit::{
    component::input::{Editor as CodeEditor, EditorState, InputEvent},
    prelude::*,
    *,
};
use serde_json::{Value, json};

use crate::{
    document::Document,
    editor::{Editor, EditorCtx},
    tokens,
};

pub struct SourceEditor {
    document: Entity<Document>,
    input: Entity<EditorState>,
    /// The document revision this view's text matches.
    revision: u64,
    _subscriptions: [Subscription; 2],
}

impl Editor for SourceEditor {
    const KIND: &'static str = "source";
    const LABEL: &'static str = "Source";

    fn build(ctx: &EditorCtx, saved: &Value, window: &mut Window, cx: &mut Context<Self>) -> Self {
        let document = ctx.document.clone();
        let (text, revision) = {
            let document = document.read(cx);
            (document.source().clone(), document.revision())
        };
        let caret = saved["caret"]
            .as_u64()
            .map_or(0, |caret| caret as usize)
            .min(text.len());
        let checker = ctx.checker.clone();
        let input = cx.new(|cx| {
            let mut input = EditorState::new(window, cx)
                .folding(false)
                .default_value(text);
            if let Some(checker) = checker {
                tokens::install(&mut input, checker, cx);
            }
            input.set_selected_range(caret..caret, cx);
            input
        });
        let edits = cx.subscribe_in(&input, window, |this, _, event: &InputEvent, _, cx| {
            if matches!(event, InputEvent::Change) {
                this.push(cx);
            }
        });
        let changes = cx.observe_in(&document, window, |this, _, window, cx| {
            this.pull(window, cx)
        });
        Self {
            document,
            input,
            revision,
            _subscriptions: [edits, changes],
        }
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).name().clone()
    }

    fn save(&self, cx: &App) -> Value {
        json!({ "caret": self.input.read(cx).cursor() })
    }
}

impl SourceEditor {
    /// Give this view's text to the document. The document ignores text it
    /// already has, which ends the echo of a change pulled in by `pull`.
    fn push(&mut self, cx: &mut Context<Self>) {
        let text = self.input.read(cx).value();
        self.revision = self.document.update(cx, |document, cx| {
            document.set_source(text, cx);
            document.revision()
        });
    }

    /// Bring this view up to date with the document, keeping its own caret.
    fn pull(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let (revision, wanted) = {
            let document = self.document.read(cx);
            (document.revision(), document.source().clone())
        };
        if revision == self.revision {
            return;
        }
        self.revision = revision;
        let held = self.input.read(cx).value();
        let Some((range, inserted)) = difference(&held, &wanted) else {
            return;
        };
        self.input.update(cx, |input, cx| {
            let caret = input.selected_range();
            input.set_selected_range(range.clone(), cx);
            input.replace(inserted.to_owned(), window, cx);
            let moved = |at| carried(at, &range, inserted.len());
            input.set_selected_range(moved(caret.start)..moved(caret.end), cx);
        });
    }
}

/// The one replacement that turns `held` into `wanted`: the byte range of
/// `held` to replace, and the text to put there. `None` when they are equal.
fn difference<'a>(held: &str, wanted: &'a str) -> Option<(Range<usize>, &'a str)> {
    if held == wanted {
        return None;
    }
    let (old, new) = (held.as_bytes(), wanted.as_bytes());
    let mut prefix = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    while !held.is_char_boundary(prefix) {
        prefix -= 1;
    }
    let limit = old.len().min(new.len()) - prefix;
    let mut suffix = old
        .iter()
        .rev()
        .zip(new.iter().rev())
        .take(limit)
        .take_while(|(a, b)| a == b)
        .count();
    while !held.is_char_boundary(old.len() - suffix) {
        suffix -= 1;
    }
    Some((
        prefix..old.len() - suffix,
        &wanted[prefix..new.len() - suffix],
    ))
}

/// Where the offset `at` lands after `replaced` became `inserted` bytes.
fn carried(at: usize, replaced: &Range<usize>, inserted: usize) -> usize {
    if at <= replaced.start {
        at
    } else if at >= replaced.end {
        at - replaced.len() + inserted
    } else {
        replaced.start + inserted
    }
}

impl Focusable for SourceEditor {
    fn focus_handle(&self, cx: &App) -> FocusHandle {
        self.input.focus_handle(cx)
    }
}

impl Render for SourceEditor {
    fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
        CodeEditor::new(&self.input)
            .h_full()
            .appearance(false)
            .bordered(false)
            .aria_label("Caffeine source")
    }
}
