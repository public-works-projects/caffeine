//! The document's focus: where the source cursor is and what the language
//! says is in scope there. The checker's worker is asked once the cursor
//! and the text have been still for a moment, and an answer for an older
//! text or an older cursor is dropped.

use gpui_kit::{Context, EntityId, Task};
use web_sys::console;

use super::{Document, SETTLE};
use crate::{
    cases::Choice,
    focus::{self, Answer, Focus, Point, Scope, Span},
    module::Ask,
};

/// What the language last said of the cursor.
#[derive(Default)]
pub enum Standing {
    /// Not asked yet, or not answered.
    #[default]
    Unasked,
    Inside,
    /// In no proof: the scope of the last proof it was in is kept.
    Outside,
    Unavailable(String),
}

#[derive(Default)]
pub(super) struct Place {
    /// Where the cursor of the source editor last used is, in bytes.
    cursor: usize,
    /// The source editor that said so.
    view: Option<EntityId>,
    standing: Standing,
    /// The last scope the cursor was in, and the revision it was read for.
    scope: Option<(Scope, u64)>,
    /// Where replay or reading last stopped, and the revision it was in.
    stopped: Option<(Span, u64)>,
    /// A part of the text a view points at while the pointer is over it,
    /// and one it was asked to keep pointing at.
    hovered: Option<Span>,
    pinned: Option<Span>,
    /// What the part pointed at was got from, to be pointed out with it.
    hovered_with: Vec<Span>,
    pinned_with: Vec<Span>,
    /// The page of the solver's reply chosen for every view of its cases,
    /// and how many times one was. It holds until the focus moves.
    chosen: (u64, Option<Choice>),
    /// An assertion of the chosen page's query that a view points at,
    /// zero-based. It holds as long as the choice does.
    assertion: Option<usize>,
    /// Where the source cursor is asked to go, and how many times it was.
    jump: (u64, usize),
    /// The question in flight. Replacing it abandons the older one.
    _scope: Option<Task<()>>,
}

impl Document {
    /// What the views of one proof or one case are to show. It stays while
    /// the cursor is outside every proof and while the text does not parse.
    pub fn focus(&self) -> Option<&Focus> {
        self.scope().map(|scope| &scope.focus)
    }

    /// What was in scope at the cursor when it was last in a proof.
    pub fn scope(&self) -> Option<&Scope> {
        self.place.scope.as_ref().map(|(scope, _)| scope)
    }

    /// Whether the scope was read for the text as it stands, so that its
    /// spans are places in this text.
    pub fn scope_current(&self) -> bool {
        (self.place.scope.as_ref()).is_some_and(|(_, revision)| *revision == self.revision)
    }

    /// The part of the text as it stands where replay or reading stopped.
    /// Under Steps, where its diagnostic is.
    pub fn stopped(&self) -> Option<Span> {
        if self.steps() {
            return self.step_error();
        }
        let current = |(_, revision): &(Span, u64)| *revision == self.revision;
        self.place.stopped.filter(current).map(|(span, _)| span)
    }

    pub fn standing(&self) -> &Standing {
        &self.place.standing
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
        self.locate(cx);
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

    /// Keep `span` pointed out until the cursor moves; again to let go.
    pub fn pin(&mut self, span: Span, cx: &mut Context<Self>) {
        self.pin_with(span, &[], cx);
    }

    /// The same, with what the part was got from.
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

    /// Forget what either checker said of the cursor and what the views
    /// pointed at; where the cursor is, and in which view, stays.
    pub(super) fn forget_place(&mut self) {
        let place = &mut self.place;
        (place.standing, place.scope, place.stopped) = (Standing::Unasked, None, None);
        (place.hovered, place.pinned) = (None, None);
        (place.hovered_with, place.pinned_with) = (Vec::new(), Vec::new());
        (place.chosen.1, place.assertion, place._scope) = (None, None, None);
    }

    /// The page chosen for every view of the solver's cases, and the
    /// number of that choice.
    pub fn chosen(&self) -> (u64, Option<&Choice>) {
        (self.place.chosen.0, self.place.chosen.1.as_ref())
    }

    /// The assertion pointed at in the chosen page's query, zero-based.
    pub fn assertion(&self) -> Option<usize> {
        self.place
            .assertion
            .filter(|_| self.place.chosen.1.is_some())
    }

    /// Point at an assertion of the page chosen with it.
    /// Its place in the text, when it has one, is pointed out in place of
    /// the page's.
    pub(super) fn mark_assertion(
        &mut self,
        assertion: usize,
        span: Option<Span>,
        cx: &mut Context<Self>,
    ) {
        self.place.assertion = Some(assertion);
        if span.is_some() {
            self.place.pinned = span;
        }
        cx.notify();
    }

    /// Choose a page for every view, and point its part of the text out.
    pub(super) fn choose(&mut self, choice: Choice, span: Option<Span>, cx: &mut Context<Self>) {
        self.place.chosen = (self.place.chosen.0 + 1, Some(choice));
        self.place.assertion = None;
        self.place.pinned = span;
        cx.notify();
    }

    /// Ask the source editor in use to put its cursor at a one-based line
    /// and column, as diagnostics give them.
    pub fn go_to(&mut self, line: usize, column: usize, cx: &mut Context<Self>) {
        let start: usize = (self.source.split_inclusive('\n'))
            .take(line.saturating_sub(1))
            .map(str::len)
            .sum();
        let rest = &self.source[start.min(self.source.len())..];
        let within = rest.char_indices().nth(column.saturating_sub(1));
        let offset = start + within.map_or(0, |(at, _)| at);
        self.go_to_offset(offset, cx);
    }

    /// Ask the source editor in use to put its cursor at a byte offset.
    pub fn go_to_offset(&mut self, offset: usize, cx: &mut Context<Self>) {
        self.place.jump = (self.place.jump.0 + 1, offset.min(self.source.len()));
        cx.notify();
    }

    /// The latest request of `go_to`: its number and the byte offset.
    pub fn jump(&self) -> (u64, usize) {
        self.place.jump
    }

    /// The text changed: what was pointed out is no longer a place in it.
    pub(super) fn relocate(&mut self, cx: &mut Context<Self>) {
        (self.place.hovered, self.place.pinned) = (None, None);
        self.place.hovered_with.clear();
        self.place.pinned_with.clear();
        self.locate(cx);
    }

    /// Ask the language about the cursor once it and the text are still.
    pub(super) fn locate(&mut self, cx: &mut Context<Self>) {
        if self.steps() {
            return self.step_here(cx);
        }
        let Some(checker) = self.module.clone() else {
            return;
        };
        self.place._scope = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(SETTLE).await;
            let Ok((source, revision, offset)) = this.update(cx, |this, _| {
                let (source, revision) = this.text();
                (source, revision, this.place.cursor)
            }) else {
                return;
            };
            let reply = checker.request_at(Ask::Scope, &source, Some(offset));
            let Ok(Ok(json)) = reply.await else {
                return;
            };
            let _ = this.update(cx, |this, cx| {
                // Asked for this text and this cursor, or it is dropped.
                let same = this.revision == revision && this.place.cursor == offset;
                if same && !this.steps() {
                    this.place_at(focus::read(&json), revision, cx);
                }
            });
        }));
    }

    fn place_at(&mut self, answer: Answer, revision: u64, cx: &mut Context<Self>) {
        self.place.stopped = answer.stopped.map(|span| (span, revision));
        self.place.standing = match answer.point {
            Point::Scope(scope) => {
                let before = self.focus();
                if !before.is_some_and(|before| before.same_place(&scope.focus)) {
                    let note = format!("studio-ui: focus: {}", scope.focus.label());
                    console::log_1(&note.into());
                    // What was chosen gives way to where the cursor now is.
                    self.place.chosen.1 = None;
                    self.place.assertion = None;
                }
                self.place.scope = Some((scope, revision));
                Standing::Inside
            }
            Point::Outside => Standing::Outside,
            Point::Unavailable(error) => Standing::Unavailable(error),
        };
        cx.notify();
    }
}
