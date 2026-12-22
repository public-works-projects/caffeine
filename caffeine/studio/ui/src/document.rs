//! The shared document: the source text and the checker's latest answer.
//!
//! It is owned by the workspace, outside every area. Editors are views onto
//! it and never own it.

use std::{rc::Rc, time::Duration};

use gpui_kit::{Context, SharedString, Task};

use crate::{
    checker::{Ask, Checker},
    reply::Reply,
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

pub struct Document {
    name: SharedString,
    source: SharedString,
    /// Counts changes of `source`, so a view can tell whether it is behind.
    revision: u64,
    state: CheckState,
    checker: Option<Rc<Checker>>,
    /// The check in flight. Replacing it abandons the older request, so a
    /// stale reply never becomes the answer.
    _check: Option<Task<()>>,
}

impl Document {
    pub fn new(
        name: &str,
        source: &str,
        checker: Option<Rc<Checker>>,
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
        cx.notify();
        self._check = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(delay).await;
            let Ok(source) = this.update(cx, |this, _| this.source.clone()) else {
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
                cx.notify();
            });
        }));
    }
}
