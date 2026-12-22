//! The shared document: the source text, the checker's latest answer and,
//! for an open goal, the solver's suggestion.
//!
//! It is owned by the workspace, outside every area. Editors are views onto
//! it and never own it.

use std::{cell::Cell, mem, rc::Rc, time::Duration};

use futures::future::{Either, select};
use gpui_kit::{Context, SharedString, Task};

use crate::{
    module::Outcome,
    module::{Ask, Module},
    reply::Reply,
    solver::{SOLVE_TIMEOUT, Solver},
    suggestion::Suggestion,
};

/// Typing pauses this long before the source is sent to the checker.
const DEBOUNCE: Duration = Duration::from_millis(250);

/// What is known about the current text.
pub enum CheckState {
    /// A request is on its way or being checked; any older answer is stale.
    Pending,
    Answered(Reply),
    /// The worker could not be reached or sent something unreadable.
    Failed(String),
}

/// What Z3 has said about the open goal of the current text.
pub enum Discovery {
    /// The text is not open, or has not been checked yet.
    Idle,
    Pending,
    Answered(Suggestion),
    /// The solver timed out, aborted or could not be reached.
    Failed(String),
}

/// The solver's latest reply and whether the text has changed since.
pub struct Observed<'a> {
    pub reply: &'a Suggestion,
    pub stale: bool,
}

/// Held by a view that shows the solver's cases whether or not a goal is
/// open. While one is held, every change of the text is put to the solver.
pub struct Watch(Rc<Cell<usize>>);

impl Drop for Watch {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

pub struct Document {
    name: SharedString,
    source: SharedString,
    /// Counts changes of `source`, so a view can tell whether it is behind.
    revision: u64,
    state: CheckState,
    checker: Option<Rc<Module>>,
    /// The check in flight. Replacing it abandons the older request, so a
    /// stale reply never becomes the answer.
    _check: Option<Task<()>>,
    discovery: Discovery,
    /// The reply for an older text, kept until a newer one arrives.
    outdated: Option<Suggestion>,
    watchers: Rc<Cell<usize>>,
    solver: Solver,
    /// The suggestion in flight, for the text the last check found open.
    _discover: Option<Task<()>>,
}

impl Document {
    pub fn new(
        name: &str,
        source: &str,
        checker: Option<Rc<Module>>,
        cx: &mut Context<Self>,
    ) -> Self {
        let state = match checker {
            Some(_) => CheckState::Pending,
            None => CheckState::Failed("the worker could not be started".to_owned()),
        };
        let mut this = Self {
            name: SharedString::new(name),
            source: SharedString::new(source),
            revision: 0,
            state,
            checker,
            _check: None,
            discovery: Discovery::Idle,
            outdated: None,
            watchers: Rc::default(),
            solver: Solver::default(),
            _discover: None,
        };
        this.check_after(Duration::ZERO, cx);
        this
    }

    pub fn name(&self) -> &SharedString {
        &self.name
    }

    pub fn source(&self) -> &SharedString {
        &self.source
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn state(&self) -> &CheckState {
        &self.state
    }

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

    /// Replace the text. Setting the text it already has changes nothing and
    /// notifies no one, which is what stops two views echoing each other.
    pub fn set_source(&mut self, source: SharedString, cx: &mut Context<Self>) {
        if source == self.source {
            return;
        }
        self.source = source;
        self.revision += 1;
        self.check_after(DEBOUNCE, cx);
    }

    /// Show the answer as pending, then check the text as it stands after `delay`.
    fn check_after(&mut self, delay: Duration, cx: &mut Context<Self>) {
        let Some(checker) = self.checker.clone() else {
            return;
        };
        self.state = CheckState::Pending;
        self.forget_discovery();
        cx.notify();
        self._check = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(delay).await;
            let Ok((source, revision)) = this.update(cx, |this, _| this.text()) else {
                return;
            };
            let outcome = checker
                .request(Ask::Check, &source)
                .await
                .unwrap_or_else(|_| Err("the worker dropped the request".to_owned()));
            let _ = this.update(cx, |this, cx| {
                this.state = match outcome.and_then(|json| Reply::parse(&json)) {
                    Ok(reply) => CheckState::Answered(reply),
                    Err(message) => CheckState::Failed(message),
                };
                let open = matches!(&this.state, CheckState::Answered(reply) if reply.is_open());
                if open || this.watchers.get() > 0 {
                    this.discover(source, revision, cx);
                }
                cx.notify();
            });
        }));
    }

    /// The text and the revision it belongs to, which travel together.
    fn text(&self) -> (SharedString, u64) {
        (self.source.clone(), self.revision)
    }

    /// The text changed: a suggestion for the older text is worthless. A
    /// query still running is cancelled by terminating its worker.
    fn forget_discovery(&mut self) {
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
    fn discover(&mut self, source: SharedString, revision: u64, cx: &mut Context<Self>) {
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
