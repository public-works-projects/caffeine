//! The document's dealings with the solver: when it is asked, how a query
//! is cancelled, and what happens to its reply.

use std::mem;

use futures::{
    channel::oneshot,
    future::{Either, select},
};
use gpui_kit::{Context, SharedString};
use web_sys::console;

use super::{CheckState, Discovery, Document, Observed, Watch};
use crate::{
    cases::{self, Choice},
    module::Outcome,
    solver::SOLVE_TIMEOUT,
    suggestion::Suggestion,
};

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

    /// Show the page at `index` of the reply for the text as it stands in
    /// every view of the cases, and point its part of the text out.
    pub fn choose_case(&mut self, index: usize, cx: &mut Context<Self>) {
        let Discovery::Answered(reply) = &self.discovery else {
            return;
        };
        let Some(case) = reply.cases.get(index) else {
            return;
        };
        let (choice, span) = (Choice::of(case), case.source_range);
        let note = format!("studio-ui: case chosen: {}", cases::label(case));
        console::log_1(&note.into());
        self.choose(choice, span, cx);
    }

    /// Choose the page of the case at `index` and point at one of the
    /// assertions of its query, zero-based.
    pub fn point_assertion(&mut self, index: usize, assertion: usize, cx: &mut Context<Self>) {
        self.choose_case(index, cx);
        let Discovery::Answered(reply) = &self.discovery else {
            return;
        };
        let spans = reply.cases.get(index).map(|case| &case.origin_spans);
        let span = spans.and_then(|spans| spans.get(assertion).copied().flatten());
        self.mark_assertion(assertion, span, cx);
    }

    /// Whether what the solver's views show is the inspection example and
    /// not a reply about the text.
    pub fn inspection(&self) -> bool {
        self.inspection
    }

    /// Put the language's sort-specialization example to the solver in place
    /// of the text, which is left as it is. Its reply is shown until the text
    /// is next put to the solver.
    #[allow(dead_code)]
    pub fn inspect_specialization(&mut self, cx: &mut Context<Self>) {
        // The solver's views show nothing while Steps is the checker.
        if self.steps() {
            return;
        }
        self.forget_discovery();
        self.outdated = None;
        self.inspection = true;
        let reply = self.solver.specialization();
        self.await_solver(reply, self.revision, cx);
        console::log_1(&"studio-ui: inspection example asked: specialization".into());
        cx.notify();
    }

    /// Leave the inspection example: the solver is asked about the text
    /// again, if the checker has answered for it.
    pub fn leave_inspection(&mut self, cx: &mut Context<Self>) {
        if !self.inspection {
            return;
        }
        self.forget_discovery();
        if matches!(self.state, CheckState::Answered(_)) {
            let (source, revision) = self.text();
            self.discover(source, revision, cx);
        }
        cx.notify();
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
        let before = mem::replace(&mut self.discovery, Discovery::Idle);
        // The inspection example was never about the text, old or new.
        if let (Discovery::Answered(reply), false) = (before, self.inspection) {
            self.outdated = Some(reply);
        }
        self.inspection = false;
        self._discover = None;
    }

    /// Ask Z3 about `source`, which the checker has just answered for. The
    /// check was debounced, so this follows the same pause in typing.
    pub(super) fn discover(&mut self, source: SharedString, revision: u64, cx: &mut Context<Self>) {
        let reply = self.solver.suggest(&source);
        self.await_solver(reply, revision, cx);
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
