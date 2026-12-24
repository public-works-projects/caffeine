//! The document's places: where the source cursor is, what the views point
//! out in the text, and where the cursor is asked to go.

use gpui_kit::{Context, EntityId};

use super::Document;
use crate::focus::Span;

#[derive(Default)]
pub(super) struct Place {
    /// Where the cursor of the source editor last used is, in bytes.
    cursor: usize,
    /// The source editor that said so.
    view: Option<EntityId>,
    /// A part of the text a view points at while the pointer is over it,
    /// and one it was asked to keep pointing at.
    hovered: Option<Span>,
    pinned: Option<Span>,
    /// What the part pointed at was got from, to be pointed out with it.
    hovered_with: Vec<Span>,
    pinned_with: Vec<Span>,
    /// Where the source cursor is asked to go, and how many times it was.
    jump: (u64, usize),
}

impl Document {
    /// Where Steps' diagnostic is, in the text as it stands.
    pub fn stopped(&self) -> Option<Span> {
        self.step_error()
    }

    /// The source editor whose cursor the focus follows.
    pub fn cursor_view(&self) -> Option<EntityId> {
        self.place.view
    }

    /// Told by the source editor `view` where its cursor is.
    pub fn set_cursor(&mut self, view: EntityId, offset: usize, cx: &mut Context<Self>) {
        if self.place.cursor != offset && self.place.pinned.take().is_some() {
            self.place.pinned_with.clear();
            cx.notify();
        }
        self.place.view = Some(view);
        self.place.cursor = offset;
        self.step_here(cx);
    }

    /// The part of the text the source editors are to point out. It is
    /// always a place in the text as it stands: a change of the text
    /// lets go of it.
    pub fn pointed(&self) -> Option<Span> {
        self.place.hovered.or(self.place.pinned)
    }

    /// The parts of the text that what is pointed at was got from, which
    /// the source editors point out more faintly beside it.
    pub fn pointed_with(&self) -> &[Span] {
        match self.place.hovered {
            Some(_) => &self.place.hovered_with,
            None => &self.place.pinned_with,
        }
    }

    /// Point `span` out while the pointer is over what it belongs to.
    pub fn hover(&mut self, span: Option<Span>, cx: &mut Context<Self>) {
        self.hover_with(span, &[], cx);
    }

    /// The same, with what the part was got from.
    pub fn hover_with(&mut self, span: Option<Span>, with: &[Span], cx: &mut Context<Self>) {
        if self.place.hovered != span || self.place.hovered_with != with {
            self.place.hovered = span;
            self.place.hovered_with = with.to_vec();
            cx.notify();
        }
    }

    /// Keep `span` pointed out until the cursor moves, with what the part
    /// was got from; again to let go.
    pub fn pin_with(&mut self, span: Span, with: &[Span], cx: &mut Context<Self>) {
        let pinned = Some(span).filter(|_| self.place.pinned != Some(span));
        self.place.pinned_with = pinned.map(|_| with.to_vec()).unwrap_or_default();
        self.place.pinned = pinned;
        cx.notify();
    }

    /// The cursor of the source editor in use, at a place Steps can be
    /// asked about: within the text and between two characters.
    pub(super) fn cursor(&self) -> usize {
        let mut cursor = self.place.cursor.min(self.source.len());
        while !self.source.is_char_boundary(cursor) {
            cursor -= 1;
        }
        cursor
    }

    /// Keep `span` pointed out until the cursor moves, whatever was.
    pub(super) fn point(&mut self, span: Option<Span>, cx: &mut Context<Self>) {
        self.place.pinned = span;
        self.place.pinned_with.clear();
        cx.notify();
    }

    /// Ask the source editor in use to put its cursor at a byte offset.
    pub fn go_to_offset(&mut self, offset: usize, cx: &mut Context<Self>) {
        self.place.jump = (self.place.jump.0 + 1, offset.min(self.source.len()));
        cx.notify();
    }

    /// The latest request of `go_to_offset`: its number and the byte offset.
    pub fn jump(&self) -> (u64, usize) {
        self.place.jump
    }

    /// The text changed: what was pointed out is no longer a place in it.
    pub(super) fn relocate(&mut self, cx: &mut Context<Self>) {
        (self.place.hovered, self.place.pinned) = (None, None);
        self.place.hovered_with.clear();
        self.place.pinned_with.clear();
        self.step_here(cx);
    }
}
