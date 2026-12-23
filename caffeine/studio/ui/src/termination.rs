//! The termination editor: the recursive proof groups of the text, how each
//! call compares with its caller, and the `decreases` lines a search
//! proposes. It asks the checker's worker, never Z3, and only while shown.

mod table;

use std::rc::Rc;

use gpui_kit::{
    component::{
        ActiveTheme, Sizable,
        button::{Button, ButtonVariants},
    },
    prelude::*,
    *,
};
use serde_json::Value;
use web_sys::console;

use crate::{
    cases::{self, Notes, Tone},
    document::{CheckState, Document},
    editor::{Editor, EditorCtx},
    module::{Ask, Module},
    recursion::Recursion,
};

enum Search {
    Idle,
    Pending,
    Failed(String),
    Answered(Recursion),
}

pub struct TerminationEditor {
    document: Entity<Document>,
    checker: Option<Rc<Module>>,
    focus: FocusHandle,
    search: Search,
    /// The revision of the text the search was last asked about.
    asked: Option<u64>,
    _task: Option<Task<()>>,
    _changes: Subscription,
}

impl Editor for TerminationEditor {
    const KIND: &'static str = "termination";
    const LABEL: &'static str = "Termination";

    fn build(ctx: &EditorCtx, _: &Value, _: &mut Window, cx: &mut Context<Self>) -> Self {
        let mut this = Self {
            document: ctx.document.clone(),
            checker: ctx.checker.clone(),
            focus: cx.focus_handle(),
            search: Search::Idle,
            asked: None,
            _task: None,
            _changes: cx.observe(&ctx.document, |this, _, cx| this.follow(cx)),
        };
        this.follow(cx);
        this
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).title()
    }

    fn subject(&self, cx: &App) -> Option<SharedString> {
        cases::subject(self.document.read(cx))
    }
}

impl Focusable for TerminationEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

impl TerminationEditor {
    /// Search once for each text the checker has answered for, so the search
    /// follows the same pause in typing as the check.
    fn follow(&mut self, cx: &mut Context<Self>) {
        cx.notify();
        let document = self.document.read(cx);
        let revision = document.revision();
        let settled = matches!(document.state(), CheckState::Answered(_));
        if !settled || self.asked == Some(revision) {
            return;
        }
        let Some(checker) = self.checker.clone() else {
            self.search = Search::Failed("the worker could not be started".to_owned());
            return;
        };
        self.asked = Some(revision);
        self.search = Search::Pending;
        let reply = checker.request(Ask::Termination, document.source());
        self._task = Some(cx.spawn(async move |this, cx| {
            let outcome = reply
                .await
                .unwrap_or_else(|_| Err("the worker dropped the request".to_owned()));
            let _ = this.update(cx, |this, cx| {
                this.search = match outcome.and_then(|json| Recursion::parse(&json)) {
                    Ok(reply) => Search::Answered(reply),
                    Err(message) => Search::Failed(message),
                };
                cx.notify();
            });
        }));
    }

    /// Whether what is shown was worked out for the text as it stands.
    fn current(&self, cx: &App) -> bool {
        self.asked == Some(self.document.read(cx).revision())
    }

    /// Put the reply's edited text in place of the text, as one edit. A
    /// reply for an older text is never applied.
    fn insert(&mut self, cx: &mut Context<Self>) {
        let Search::Answered(reply) = &self.search else {
            return;
        };
        let Some(edited) = reply.edited.clone().filter(|_| self.current(cx)) else {
            return;
        };
        let note = format!("studio-ui: measures inserted ({} bytes)", edited.len());
        console::log_1(&note.into());
        self.document
            .update(cx, |document, cx| document.set_source(edited.into(), cx));
    }

    /// Where the search stands, and what the reply says besides its groups.
    fn standing(&self, cx: &App) -> Notes {
        let mut notes = Notes::new();
        let reply = match &self.search {
            Search::Idle => return vec![("Waiting for the check.".to_owned(), Tone::Muted)],
            Search::Pending => return vec![("Searching…".to_owned(), Tone::Muted)],
            Search::Failed(message) => return vec![(message.clone(), Tone::Danger)],
            Search::Answered(reply) => reply,
        };
        if !self.current(cx) {
            notes.push(("stale: from an older text".to_owned(), Tone::Warning));
        }
        if let Some(error) = &reply.error {
            let at = format!("Input error · line {}, column {}", error.line, error.column);
            notes.push((at, Tone::Danger));
            notes.push((error.message.clone(), Tone::Plain));
        } else if reply.groups.is_empty() {
            notes.push(("No recursive proof group.".to_owned(), Tone::Muted));
        } else {
            notes.push((
                format!("Recursive proof groups ({})", reply.groups.len()),
                Tone::Plain,
            ));
        }
        for partial in &reply.partial_definitions {
            let missing = partial.missing.join(", ");
            let line = format!("Definition {} has no equation for {missing}.", partial.name);
            notes.push((line, Tone::Warning));
        }
        notes
    }

    /// What inserting would do, and the one button that does it.
    fn outcome(&self, reply: &Recursion, cx: &mut Context<Self>) -> Option<Div> {
        let proposed = reply.groups.iter().any(|group| group.proposal.is_some());
        if !proposed {
            return None;
        }
        let theme = cx.theme();
        let row = div().flex().flex_wrap().items_center().gap_2();
        if reply.edited.is_none() {
            let why = "Not inserted for you: the reply has no edited text for these lines.";
            return Some(row.text_color(theme.muted_foreground).child(why));
        }
        let (effect, color) = match reply.edited_checked {
            Some(true) => ("With these lines the text is Checked.", theme.success),
            _ => (
                "With these lines the text is still not Checked.",
                theme.warning,
            ),
        };
        let row = row.child(div().text_color(color).child(effect));
        if !self.current(cx) {
            return Some(row);
        }
        let insert = cx.listener(|this, _, _, cx| this.insert(cx));
        Some(
            row.child(
                Button::new("insert")
                    .xsmall()
                    .primary()
                    .label("Insert these lines")
                    .on_click(insert),
            ),
        )
    }
}

impl Render for TerminationEditor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        // Nothing of the other checker's is shown while Steps is chosen.
        if self.document.read(cx).steps() {
            return cases::beside_steps(&self.focus, cases::NO_MEASURES, cx);
        }
        self.usual(window, cx).into_any_element()
    }
}

impl TerminationEditor {
    /// The view while the default checker is the one chosen.
    fn usual(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let notes = self.standing(cx);
        let stale = !self.current(cx);
        let mut body =
            (div().flex().flex_col().gap_2().px_2().py_1()).when(stale, |body| body.opacity(0.5));
        if let Search::Answered(reply) = &self.search {
            let reply = reply.clone();
            let focus = self.document.read(cx).focus();
            let groups = (reply.groups.iter()).map(|group| table::group(group, focus, cx));
            body = body.children(groups.collect::<Vec<_>>());
            body = body.children(self.outcome(&reply, cx));
        }
        div()
            .id("termination")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .child(cases::block(notes, cx))
            .child(body)
    }
}
