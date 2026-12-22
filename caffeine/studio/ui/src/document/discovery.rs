//! The document's dealings with the solver: when it is asked, how a query
//! is cancelled, and what happens to its reply.

use std::mem;

use futures::future::{Either, select};
use gpui_kit::{Context, SharedString};
use web_sys::console;

use super::{CheckState, Discovery, Document, Observed, Watch};
use crate::{module::Outcome, solver::SOLVE_TIMEOUT, suggestion::Suggestion};

impl Document {
    pub fn discovery(&self) -> &Discovery {
        &self.discovery
    }

    pub fn observed(&self) -> Option<Observed<'_>> {
        match &self.discovery {
            Discovery::Answered(reply) => Some(Observed {
                reply,
                stale: false,
            }),
            _ => (self.outdated.as_ref()).map(|reply| Observed { reply, stale: true }),
        }
    }

    /// Register a view of the solver's cases. If the current text has been
    /// checked and the solver was not asked about it, it is asked now.
    pub fn watch(&mut self, cx: &mut Context<Self>) -> Watch {
        self.watchers.set(self.watchers.get() + 1);
        let checked = matches!(self.state, CheckState::Answered(_));
        if checked && matches!(self.discovery, Discovery::Idle) {
            let (source, revision) = self.text();
            self.discover(source, revision, cx);
            cx.notify();
        }
        Watch(self.watchers.clone())
    }

    /// Replace the text with the source replay accepted. Only a reply for
    /// exactly the current text is held as answered, so a proposal made for
    /// other text is never applied. The new text is checked like any edit.
    pub fn accept_proposal(&mut self, cx: &mut Context<Self>) {
        let Discovery::Answered(reply) = &self.discovery else {
            return;
        };
        let Some(proposal) = reply.proposal.clone() else {
            return;
        };
        let note = format!("studio-ui: proposal inserted ({} bytes)", proposal.len());
        console::log_1(&note.into());
        self.set_source(proposal.into(), cx);
    }

    /// The text changed: a suggestion for the older text is worthless. A
    /// query still running is cancelled by terminating its worker.
    pub(super) fn forget_discovery(&mut self) {
        if matches!(self.discovery, Discovery::Pending) {
            self.solver.discard();
        }
        if let Discovery::Answered(reply) = mem::replace(&mut self.discovery, Discovery::Idle) {
            self.outdated = Some(reply);
        }
        self._discover = None;
    }

    /// Ask Z3 about `source`, which the checker has just answered for. The
    /// check was debounced, so this follows the same pause in typing.
    pub(super) fn discover(&mut self, source: SharedString, revision: u64, cx: &mut Context<Self>) {
        self.discovery = Discovery::Pending;
        let reply = self.solver.suggest(&source);
        self._discover = Some(cx.spawn(async move |this, cx| {
            let timeout = Box::pin(cx.background_executor().timer(SOLVE_TIMEOUT));
            let outcome = match select(reply, timeout).await {
                Either::Left((reply, _)) => {
                    reply.unwrap_or_else(|_| Err("the solver worker stopped".to_owned()))
                }
                Either::Right(_) => Err(format!(
                    "no answer within {} s; the solver was stopped",
                    SOLVE_TIMEOUT.as_secs()
                )),
            };
            let _ = this.update(cx, |this, cx| this.discovered(revision, outcome, cx));
        }));
    }

    /// Take the solver's answer for `revision`, unless the text has moved on.
    fn discovered(&mut self, revision: u64, outcome: Outcome, cx: &mut Context<Self>) {
        if revision != self.revision {
            return;
        }
        let answer = outcome.and_then(|json| Suggestion::parse(&json));
        // A timeout, an abort or a failed solver leaves a module that must go.
        if !matches!(&answer, Ok(reply) if !reply.solver_failed) {
            self.solver.discard();
        }
        self.discovery = match answer {
            Ok(reply) => {
                self.outdated = None;
                Discovery::Answered(reply)
            }
            Err(message) => Discovery::Failed(message),
        };
        cx.notify();
    }
}
