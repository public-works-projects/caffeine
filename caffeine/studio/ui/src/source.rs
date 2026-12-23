//! The source editor: an editable view onto the document's text.
//!
//! Each view has its own kit editor state, so its own caret, selection,
//! scroll position and undo history. The text itself is the document's: a
//! change here is pushed to the document, and a change made elsewhere is
//! pulled in as one replacement of the part that differs.
//!
//! The cursor of the view last used sets the document's focus, and every
//! view marks the focused proof or arm in its gutter. With several cursors
//! the one the kit calls active counts.

use std::ops::Range;

use gpui_kit::{
    component::{
        ActiveTheme,
        input::{
            Editor as CodeEditor, EditorState, GutterDecoration, GutterDecorationCollection,
            InputEvent, RangeDecoration, RangeDecorationCollection, RangeDecorationStyle,
        },
    },
    prelude::*,
    *,
};
use serde_json::{Value, json};

use crate::{
    document::{Checker, Document},
    editor::{Editor, EditorCtx},
    focus::Span,
    tokens,
};

#[derive(Default, PartialEq)]
struct Marked {
    /// The proof or arm in focus.
    around: Option<Span>,
    line: Option<Span>,
    pointed: Option<Span>,
    /// What the part pointed at was got from.
    with: Vec<Span>,
    stopped: Option<Span>,
}

pub struct SourceEditor {
    document: Entity<Document>,
    input: Entity<EditorState>,
    /// The document revision this view's text matches.
    revision: u64,
    /// The cursor as the document was last told it.
    caret: usize,
    /// The gutter bars beside the focus and the statement the cursor is
    /// on, the part of the text another view points out, and what all of
    /// them were last drawn for.
    marks: GutterDecorationCollection,
    pointer: RangeDecorationCollection,
    marked: Marked,
    /// The last request to move the cursor that was seen.
    jumped: u64,
    /// The checker the text was last coloured for.
    coloured: Checker,
    _subscriptions: [Subscription; 3],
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
        let mut marks = None;
        let input = cx.new(|cx| {
            let mut input = EditorState::new(window, cx)
                .folding(false)
                .default_value(text);
            if let Some(checker) = checker {
                tokens::install(&mut input, checker, Some(document.clone()), cx);
            }
            input.set_selected_range(caret..caret, cx);
            marks = Some((
                input.create_gutter_decorations_collection(Vec::new(), cx),
                input.create_range_decorations_collection(Vec::new(), cx),
            ));
            input
        });
        let edits = cx.subscribe_in(&input, window, |this, _, event: &InputEvent, _, cx| {
            match event {
                InputEvent::Change => this.push(cx),
                // The view now in use is the one whose cursor counts.
                InputEvent::Focus => this.report(true, cx),
                _ => {}
            }
        });
        let moves = cx.observe_in(&input, window, |this, _, window, cx| {
            let active = this.input.focus_handle(cx).is_focused(window);
            this.report(active, cx);
        });
        let changes = cx.observe_in(&document, window, |this, _, window, cx| {
            this.pull(window, cx);
            this.recolour(window, cx);
            this.jump(window, cx);
            this.mark(cx);
        });
        let (marks, pointer) = marks.expect("the input was built");
        let jumped = document.read(cx).jump().0;
        let coloured = document.read(cx).checker();
        let mut this = Self {
            document,
            input,
            revision,
            caret,
            marks,
            pointer,
            marked: Marked::default(),
            jumped,
            coloured,
            _subscriptions: [edits, changes, moves],
        };
        this.report(true, cx);
        this.mark(cx);
        this
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).title()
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

    /// Tell the document where the cursor is. A view speaks when it is the
    /// one in use (`active`), or was the last to speak and its cursor has
    /// moved, as it does when text is inserted before it from elsewhere.
    fn report(&mut self, active: bool, cx: &mut Context<Self>) {
        let cursor = self.input.read(cx).cursor();
        let view = cx.entity_id();
        let mine = self.document.read(cx).cursor_view() == Some(view);
        if !(active || mine) || (mine && cursor == self.caret) {
            return;
        }
        self.caret = cursor;
        self.document
            .update(cx, |document, cx| document.set_cursor(view, cursor, cx));
    }

    /// Draw what the document's focus asks for, when that has changed: a
    /// bar beside the focused proof or arm, a stronger one beside the
    /// statement the cursor is on, a fill over what another view points
    /// out, and a frame around where replay stopped. Places read for an older text are left as they are,
    /// where the kit has kept them on their lines.
    fn mark(&mut self, cx: &mut Context<Self>) {
        let document = self.document.read(cx);
        // The proof in focus and the line in it, when they were read for
        // the text as it stands; `None` when they were read for an older
        // one, and nothing when the checker has said nothing.
        let read = match document.checker() {
            Checker::Default => match document.scope() {
                Some(scope) if document.scope_current() => {
                    let line = Some(scope.line).filter(|line| !line.range().is_empty());
                    Some((Some(scope.focus.span), line))
                }
                Some(_) => None,
                None => Some((None, None)),
            },
            // Steps says which proof the cursor is in, and no more of the line.
            Checker::Steps => match document.stepped() {
                Some(stepped) if stepped.stale => None,
                Some(stepped) => {
                    let scope = stepped.reply.scope.as_ref();
                    Some((scope.map(|scope| scope.span), None))
                }
                None => Some((None, None)),
            },
        };
        let (around, line) = read.unwrap_or((self.marked.around, self.marked.line));
        let wanted = Marked {
            around,
            line,
            pointed: document.pointed(),
            with: document.pointed_with().to_vec(),
            stopped: document.stopped(),
        };
        if wanted == self.marked {
            return;
        }
        let (primary, danger) = (cx.theme().primary, cx.theme().danger);
        let bar = |span: Span, opacity| {
            GutterDecoration::new(span.range()).with_color(primary.opacity(opacity))
        };
        let around = wanted.around.map(|around| bar(around, 0.45));
        let around = around.into_iter();
        let bars = around.chain(wanted.line.map(|line| bar(line, 1.)));
        self.marks.set(bars.collect(), cx);
        let fill = |span: Span, opacity| {
            RangeDecoration::new(span.range())
                .with_style(RangeDecorationStyle::Fill)
                .with_color(primary.opacity(opacity))
        };
        // What it was got from is pointed out more faintly than the part.
        let with = wanted.with.iter().map(|span| fill(*span, 0.16));
        let fill = (wanted.pointed.map(|span| fill(span, 0.3)).into_iter()).chain(with);
        // A frame in the danger colour around where replay stopped.
        let frame = wanted.stopped.map(|span| {
            RangeDecoration::new(span.range())
                .with_style(RangeDecorationStyle::Frame)
                .with_color(danger)
        });
        self.pointer.set(fill.chain(frame).collect(), cx);
        self.marked = wanted;
    }

    /// Have the text coloured again when another checker was chosen for
    /// it: the words of a proof are not the same to both. The editor asks
    /// for its colours only when its text changes, so the first character
    /// is put in place of itself.
    fn recolour(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let checker = self.document.read(cx).checker();
        if checker == self.coloured {
            return;
        }
        self.coloured = checker;
        self.input.update(cx, |input, cx| {
            let text = input.value();
            let Some(first) = text.chars().next() else {
                return;
            };
            let caret = input.selected_range();
            input.set_selected_range(0..first.len_utf8(), cx);
            input.replace(first.to_string(), window, cx);
            input.set_selected_range(caret.start..caret.end, cx);
        });
    }

    /// Put the cursor where the document was asked to have it, in the view
    /// whose cursor counts, and take the keyboard.
    fn jump(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let (asked, offset) = self.document.read(cx).jump();
        if asked == self.jumped {
            return;
        }
        self.jumped = asked;
        let view = self.document.read(cx).cursor_view();
        if view.is_some_and(|view| view != cx.entity_id()) {
            return;
        }
        self.input.update(cx, |input, cx| {
            let offset = offset.min(input.value().len());
            input.set_selected_range(offset..offset, cx);
        });
        let keyboard = self.input.focus_handle(cx);
        window.focus(&keyboard, cx);
        self.report(true, cx);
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
