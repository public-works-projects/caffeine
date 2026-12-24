//! The document's dealings with the Steps writer and its solver: how a
//! query is cancelled, and what happens to the writer's reply.

use std::mem;

use futures::{
    channel::oneshot,
    future::{Either, select},
};
use gpui_kit::{Context, SharedString};
use web_sys::console;

use super::{Discovery, Document, Observed};
use crate::{cases, module::Outcome, solver::SOLVE_TIMEOUT, suggestion::Suggestion};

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

    /// Point out the part of the text that the page at `index` of the
    /// reply for the text as it stands is about.
    pub fn point_case(&mut self, index: usize, cx: &mut Context<Self>) {
        let Discovery::Answered(reply) = &self.discovery else {
            return;
        };
        let Some(case) = reply.cases.get(index) else {
            return;
        };
        let span = case.source_range;
        let note = format!("studio-ui: case chosen: {}", cases::label(case));
        console::log_1(&note.into());
        self.point(span, cx);
    }

    /// The text changed: a suggestion for the older text is worthless. A
    /// query still running is cancelled by terminating its worker.
    pub(super) fn forget_discovery(&mut self) {
        if matches!(self.discovery, Discovery::Pending) {
            self.solver.discard();
        }
        let before = mem::replace(&mut self.discovery, Discovery::Idle);
        if let Discovery::Answered(reply) = before {
            self.outdated = Some(reply);
        }
        self._discover = None;
    }

    /// Ask the Steps writer about `source`, which Steps has just left open.
    pub(super) fn write_steps(
        &mut self,
        source: SharedString,
        revision: u64,
        cx: &mut Context<Self>,
    ) {
        let reply = self.solver.write_steps(&source);
        self.await_solver(reply, revision, cx);
    }

    /// Wait for the solver's reply, no longer than a query may take.
    fn await_solver(
        &mut self,
        reply: oneshot::Receiver<Outcome>,
        revision: u64,
        cx: &mut Context<Self>,
    ) {
        self.discovery = Discovery::Pending;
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
