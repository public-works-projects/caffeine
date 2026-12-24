//! The document's dealings with the Steps checker, which reads every
//! document. Steps is asked once for each text and cursor, about both at
//! once, when they have been still for a moment.

use std::time::Duration;

use gpui_kit::{Context, SharedString, Task};
use web_sys::console;

use super::{DEBOUNCE, Discovery, Document, SETTLE};
use crate::{focus::Span, module::Ask, steps::Reply};

/// The checker a document is read by. Steps reads every document; what
/// was written for the checker before it is not reached any more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checker {
    #[allow(dead_code)]
    Default,
    Steps,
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

    /// Steps has answered for a new text. When it says its writer has a
    /// place to add lines, the writer is asked for them; the writer asks
    /// Z3, and Steps checks what it writes.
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
                        let unfinished = reply.can_suggest();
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
