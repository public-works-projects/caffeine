//! Which checker reads the document, and the document's dealings with the
//! Steps checker. Steps is asked once for each text and cursor, about both
//! at once, when they have been still for a moment. Neither checker is
//! ever asked in the other's place: the choice is the reader's alone.

use std::time::Duration;

use gpui_kit::{Context, SharedString, Task};
use web_sys::console;

use super::{CheckState, DEBOUNCE, Discovery, Document, SETTLE};
use crate::{
    examples,
    focus::Span,
    module::Ask,
    steps::{Reply, Status},
    storage,
};

/// The checkers a document can be read by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checker {
    /// The language's checker, with its search and Z3 behind it.
    Default,
    /// The Steps checker: every line says what holds and why; no search
    /// and no Z3.
    Steps,
}

impl Checker {
    pub const ALL: [Self; 2] = [Self::Default, Self::Steps];

    /// As the choice is shown.
    pub fn label(self) -> &'static str {
        match self {
            Self::Default => "Default",
            Self::Steps => "Steps",
        }
    }

    /// As the choice is kept.
    fn word(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Steps => "steps",
        }
    }

    /// The checker a document of this name is read by: the one last chosen
    /// for it, or else Steps for an example written for Steps and the
    /// default checker for anything else.
    pub(super) fn of(name: &str) -> Self {
        let kept = storage::checker(name);
        let kept = kept.and_then(|word| Self::ALL.into_iter().find(|which| which.word() == word));
        kept.unwrap_or(match examples::for_steps(name) {
            true => Self::Steps,
            false => Self::Default,
        })
    }
}

/// Steps' latest reply and whether the text has changed since.
pub struct Stepped<'a> {
    pub reply: &'a Reply,
    pub stale: bool,
}

#[derive(Default)]
pub(super) struct Stepping {
    /// The latest reply and the revision it was read for.
    answered: Option<(Reply, u64)>,
    /// A question is on its way.
    waiting: bool,
    failed: Option<String>,
    /// The revision the writer was last considered for: it is asked once
    /// for each text Steps leaves open, never for a move of the cursor.
    written: Option<u64>,
    /// The question in flight. Replacing it abandons the older one.
    _task: Option<Task<()>>,
}

impl Document {
    /// The checker whose answers the views are to show.
    pub fn checker(&self) -> Checker {
        self.which
    }

    pub fn steps(&self) -> bool {
        self.which == Checker::Steps
    }

    /// What Steps last said, when Steps is the checker chosen.
    pub fn stepped(&self) -> Option<Stepped<'_>> {
        let (reply, revision) = self.stepping.answered.as_ref()?;
        Some(Stepped {
            reply,
            stale: *revision != self.revision,
        })
    }

    /// Where Steps stands when it has not answered for the text as it is:
    /// still asked, or out of reach.
    pub fn stepping(&self) -> Option<Result<(), &str>> {
        if let Some(failed) = &self.stepping.failed {
            return Some(Err(failed));
        }
        let behind = self.stepped().is_none_or(|stepped| stepped.stale);
        (self.stepping.waiting && behind).then_some(Ok(()))
    }

    /// Where Steps' diagnostic is, when it is one for the text as it stands.
    pub(super) fn step_error(&self) -> Option<Span> {
        let stepped = self.stepped().filter(|stepped| !stepped.stale)?;
        stepped.reply.error.as_ref().map(|error| error.span)
    }

    /// Have the document read by `which` from now on, and keep that for
    /// documents of its name. Nothing the other checker said stays: every
    /// view starts from what the chosen one says of the text as it stands.
    pub fn set_checker(&mut self, which: Checker, cx: &mut Context<Self>) {
        if self.which == which {
            return;
        }
        self.which = which;
        storage::keep_checker(&self.name, which.word());
        self.restart(cx);
    }

    /// Forget every answer of either checker and ask the chosen one.
    pub(super) fn restart(&mut self, cx: &mut Context<Self>) {
        let note = format!("studio-ui: checker of the text: {}", self.which.label());
        console::log_1(&note.into());
        self._check = None;
        self.state = match self.module {
            Some(_) => CheckState::Pending,
            None => CheckState::Failed("the worker could not be started".to_owned()),
        };
        self.answered_before = None;
        self.forget_discovery();
        self.outdated = None;
        self.forget_place();
        self.stepping = Stepping::default();
        self.check_after(Duration::ZERO, cx);
        self.locate(cx);
        cx.notify();
    }

    /// The cursor moved while Steps is the checker.
    pub(super) fn step_here(&mut self, cx: &mut Context<Self>) {
        // A text still waiting out its pause is not asked about sooner.
        let behind = self.stepped().is_none_or(|stepped| stepped.stale);
        let delay = if behind && self.stepping.waiting {
            DEBOUNCE
        } else {
            SETTLE
        };
        self.step_after(delay, cx);
    }

    /// The text changed: what the writer proposed was for an older one.
    pub(super) fn step_anew(&mut self, delay: Duration, cx: &mut Context<Self>) {
        self.forget_discovery();
        self.stepping.written = None;
        self.step_after(delay, cx);
    }

    /// Steps has answered for a new text. When it is not checked, the
    /// writer is asked what lines it still needs; the writer asks Z3, and
    /// Steps checks what it writes. A checked text has nothing to add.
    fn write(
        &mut self,
        unfinished: bool,
        source: SharedString,
        revision: u64,
        cx: &mut Context<Self>,
    ) {
        if unfinished {
            self.write_steps(source, revision, cx);
        } else {
            self.outdated = None;
        }
    }

    /// Put the writer's edit into the text. Only a reply for exactly the
    /// text as it stands is held as answered, so an edit made for another
    /// text is never applied. The new text is checked like any edit.
    pub fn accept_edit(&mut self, cx: &mut Context<Self>) {
        let Discovery::Answered(reply) = &self.discovery else {
            return;
        };
        let Some(edit) = reply.edit.clone().filter(|_| self.steps()) else {
            return;
        };
        let (Some(before), Some(after)) =
            (self.source.get(..edit.start), self.source.get(edit.end..))
        else {
            return;
        };
        let edited = format!("{before}{}{after}", edit.text);
        let note = format!("studio-ui: lines inserted ({} bytes)", edit.text.len());
        console::log_1(&note.into());
        self.set_source(edited.into(), cx);
    }

    /// Ask Steps about the text and the cursor as they stand after `delay`.
    /// One question covers both, and a newer one abandons it.
    pub(super) fn step_after(&mut self, delay: Duration, cx: &mut Context<Self>) {
        let Some(module) = self.module.clone() else {
            self.stepping.failed = Some("the worker could not be started".to_owned());
            return;
        };
        self.stepping.waiting = true;
        cx.notify();
        self.stepping._task = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(delay).await;
            let Ok((source, revision, cursor)) = this.update(cx, |this, _| {
                let (source, revision) = this.text();
                (source, revision, this.cursor())
            }) else {
                return;
            };
            let outcome = module
                .request_at(Ask::Steps, &source, Some(cursor))
                .await
                .unwrap_or_else(|_| Err("the worker dropped the request".to_owned()));
            let _ = this.update(cx, |this, cx| {
                // Asked of this checker, for this text and this cursor, or
                // it is dropped.
                let same = this.steps() && this.revision == revision && this.cursor() == cursor;
                if !same {
                    return;
                }
                this.stepping.waiting = false;
                match outcome.and_then(|json| Reply::parse(&json)) {
                    Ok(reply) => {
                        let unfinished = matches!(reply.status(), Status::Open | Status::Invalid);
                        this.stepping.answered = Some((reply, revision));
                        this.stepping.failed = None;
                        if this.stepping.written != Some(revision) {
                            this.stepping.written = Some(revision);
                            this.write(unfinished, source, revision, cx);
                        }
                    }
                    Err(message) => {
                        this.stepping.answered = None;
                        this.stepping.failed = Some(message);
                    }
                }
                cx.notify();
            });
        }));
    }
}
