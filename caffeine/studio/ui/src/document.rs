//! The shared document: the source text, the checker's latest answer and,
//! for an open goal, the solver's suggestion.
//!
//! It is owned by the workspace, outside every area. Editors are views onto
//! it and never own it.

mod discovery;
mod place;
mod steps;

pub use place::Standing;
pub use steps::Checker;

use std::{cell::Cell, mem, rc::Rc, time::Duration};

use gpui_kit::{Context, SharedString, Task};

use crate::{
    examples,
    module::{Ask, Module},
    reply::Reply,
    solver::Solver,
    suggestion::Suggestion,
};

/// Set after the name of an example whose text has been changed.
const MODIFIED: &str = "•";

/// Typing pauses this long before the source is sent to the checker.
const DEBOUNCE: Duration = Duration::from_millis(250);

/// The cursor rests this long before the language is asked about it.
const SETTLE: Duration = Duration::from_millis(60);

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

/// The checker's latest reply and whether the text has changed since.
pub struct Answered<'a> {
    pub reply: &'a Reply,
    pub stale: bool,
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
    /// The text as the example of that name has it, when the name is an
    /// example's: the document is marked once its text differs.
    pristine: Option<&'static str>,
    source: SharedString,
    /// Counts changes of `source`, so a view can tell whether it is behind.
    revision: u64,
    state: CheckState,
    /// The checker chosen for the text. The other one is never asked.
    which: Checker,
    stepping: steps::Stepping,
    /// The worker both checkers run in.
    module: Option<Rc<Module>>,
    /// The check in flight. Replacing it abandons the older request, so a
    /// stale reply never becomes the answer.
    _check: Option<Task<()>>,
    /// The checker's reply for an older text, kept until a newer one arrives.
    answered_before: Option<Reply>,
    discovery: Discovery,
    /// The reply for an older text, kept until a newer one arrives.
    outdated: Option<Suggestion>,
    /// The solver's reply, or the one awaited, is for the language's own
    /// inspection example and says nothing about the text.
    inspection: bool,
    watchers: Rc<Cell<usize>>,
    solver: Solver,
    /// The suggestion in flight, for the text the last check found open.
    _discover: Option<Task<()>>,
    place: place::Place,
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
            pristine: examples::text(name),
            source: SharedString::new(source),
            revision: 0,
            state,
            which: Checker::of(name),
            stepping: steps::Stepping::default(),
            module: checker,
            _check: None,
            answered_before: None,
            discovery: Discovery::Idle,
            outdated: None,
            inspection: false,
            watchers: Rc::default(),
            solver: Solver::default(),
            _discover: None,
            place: place::Place::default(),
        };
        this.check_after(Duration::ZERO, cx);
        this
    }

    pub fn name(&self) -> &SharedString {
        &self.name
    }

    /// The name as headers show it: marked when the text is no longer the
    /// example it is named after.
    pub fn title(&self) -> SharedString {
        match self.pristine {
            Some(pristine) if pristine != self.source.as_ref() => {
                format!("{} {MODIFIED}", self.name).into()
            }
            _ => self.name.clone(),
        }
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

    pub fn answered(&self) -> Option<Answered<'_>> {
        match &self.state {
            CheckState::Answered(reply) => Some(Answered {
                reply,
                stale: false,
            }),
            _ => (self.answered_before.as_ref()).map(|reply| Answered { reply, stale: true }),
        }
    }

    /// Replace the text with one that has a name of its own. The name stays
    /// until another such text is loaded, whatever is edited meanwhile.
    pub fn load(&mut self, name: &str, source: SharedString, cx: &mut Context<Self>) {
        if self.name.as_ref() != name {
            self.name = SharedString::new(name);
            cx.notify();
        }
        self.pristine = examples::text(name);
        // A text of another name is read by the checker kept for that name,
        // and by no other first.
        let which = Checker::of(name);
        let other = which != self.which;
        self.which = which;
        self.set_source(source, cx);
        if other {
            self.restart(cx);
        }
    }

    /// Replace the text. Setting the text it already has changes nothing and
    /// notifies no one, which is what stops two views echoing each other.
    pub fn set_source(&mut self, source: SharedString, cx: &mut Context<Self>) {
        if source == self.source {
            return;
        }
        self.source = source;
        self.revision += 1;
        self.relocate(cx);
        self.check_after(DEBOUNCE, cx);
    }

    /// Show the answer as pending, then check the text as it stands after `delay`.
    fn check_after(&mut self, delay: Duration, cx: &mut Context<Self>) {
        if self.steps() {
            return self.step_after(delay, cx);
        }
        let Some(checker) = self.module.clone() else {
            return;
        };
        if let CheckState::Answered(reply) = mem::replace(&mut self.state, CheckState::Pending) {
            self.answered_before = Some(reply);
        }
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
                // Another checker was chosen meanwhile: this is not its answer.
                if this.steps() {
                    return;
                }
                this.state = match outcome.and_then(|json| Reply::parse(&json)) {
                    Ok(reply) => {
                        this.answered_before = None;
                        CheckState::Answered(reply)
                    }
                    Err(message) => CheckState::Failed(message),
                };
                let open = matches!(&this.state, CheckState::Answered(reply) if reply.is_open());
                if open || this.watchers.get() > 0 {
                    this.discover(source, revision, cx);
                } else {
                    // Nothing will replace the solver's older reply, so it goes.
                    this.outdated = None;
                }
                cx.notify();
            });
        }));
    }

    /// The text and the revision it belongs to, which travel together.
    fn text(&self) -> (SharedString, u64) {
        (self.source.clone(), self.revision)
    }
}
