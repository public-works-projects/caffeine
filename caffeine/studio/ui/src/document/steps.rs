//! The document's dealings with the checker. Caffeine is asked once for
//! each text and cursor, about both at once, when they have been still for
//! a moment.

use std::time::Duration;

use futures::future::Either;

use gpui_kit::{Context, SharedString, Task};
use web_sys::console;

use super::{DEBOUNCE, Discovery, Document, SETTLE};

/// Caffeine answers in milliseconds. One that has not answered after this
/// long is stopped with its worker, and the next question starts another.
const STEP_LIMIT: Duration = Duration::from_secs(15);
use crate::{focus::Span, module::Ask, steps::Reply};

/// Caffeine's latest reply and whether the text has changed since.
pub struct Stepped<'a> {
    pub reply: &'a Reply,
    pub stale: bool,
    /// The text the reply was read for, which its places are places in.
    pub source: &'a SharedString,
}

#[derive(Default)]
pub(super) struct Stepping {
    /// The latest reply, and the revision and text it was read for.
    answered: Option<(Reply, u64, SharedString)>,
    /// A question is on its way.
    waiting: bool,
    failed: Option<String>,
    /// The revision the writer was last considered for: it is asked once
    /// for each text Caffeine leaves open, never for a move of the cursor.
    written: Option<u64>,
    /// The question in flight. Replacing it abandons the older one.
    _task: Option<Task<()>>,
}

impl Document {
    /// What Caffeine last said.
    pub fn stepped(&self) -> Option<Stepped<'_>> {
        let (reply, revision, source) = self.stepping.answered.as_ref()?;
        Some(Stepped {
            reply,
            stale: *revision != self.revision,
            source,
        })
    }

    /// Where Caffeine stands when it has not answered for the text as it is:
    /// still asked, or out of reach.
    pub fn stepping(&self) -> Option<Result<(), &str>> {
        if let Some(failed) = &self.stepping.failed {
            return Some(Err(failed));
        }
        let behind = self.stepped().is_none_or(|stepped| stepped.stale);
        (self.stepping.waiting && behind).then_some(Ok(()))
    }

    /// Where Caffeine's diagnostic is, when it is one for the text as it stands.
    pub(super) fn step_error(&self) -> Option<Span> {
        let stepped = self.stepped().filter(|stepped| !stepped.stale)?;
        stepped.reply.error.as_ref().map(|error| error.span)
    }

    /// The cursor moved.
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

    /// Caffeine has answered for a new text. When it says its writer has a
    /// place to add lines, the writer is asked for them; the writer asks
    /// Z3, and Caffeine checks what it writes.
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
        let Some(edit) = reply.edit.clone() else {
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

    /// Ask Caffeine again at once, after it failed to answer.
    pub fn step_again(&mut self, cx: &mut Context<Self>) {
        self.stepping.failed = None;
        self.step_after(Duration::ZERO, cx);
    }

    /// Ask Caffeine about the text and the cursor as they stand after `delay`.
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
            let asked = module.request_at(Ask::Check, &source, Some(cursor));
            let limit = std::pin::pin!(cx.background_executor().timer(STEP_LIMIT));
            let outcome = match futures::future::select(asked, limit).await {
                Either::Left((outcome, _)) => {
                    outcome.unwrap_or_else(|_| Err("its worker dropped the question".to_owned()))
                }
                Either::Right(_) => {
                    module.stop();
                    let seconds = STEP_LIMIT.as_secs();
                    Err(format!(
                        "it did not answer within {seconds} seconds and was stopped"
                    ))
                }
            };
            let _ = this.update(cx, |this, cx| {
                // Asked for this text and this cursor, or it is dropped.
                let same = this.revision == revision && this.cursor() == cursor;
                if !same {
                    return;
                }
                this.stepping.waiting = false;
                match outcome.and_then(|json| Reply::parse(&json)) {
                    Ok(reply) => {
                        let unfinished = reply.ask_finder();
                        this.stepping.answered = Some((reply, revision, source.clone()));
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
