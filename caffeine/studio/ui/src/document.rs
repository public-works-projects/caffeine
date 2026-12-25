//! The shared document: the source text, what Caffeine last said of it and,
//! for an open proof, what its writer proposes.
//!
//! It is owned by the workspace, outside every area. Editors are views onto
//! it and never own it.

mod discovery;
mod place;
mod steps;

use std::{rc::Rc, time::Duration};

use gpui_kit::{Context, SharedString, Task};

use crate::{examples, module::Module, solver::Solver, storage, suggestion::Suggestion};

/// Set after the name of an example whose text has been changed.
const MODIFIED: &str = "•";

/// Typing pauses this long before the source is sent to the checker.
const DEBOUNCE: Duration = Duration::from_millis(250);

/// The cursor rests this long before the language is asked about it.
const SETTLE: Duration = Duration::from_millis(60);

/// What the writer has said about the current text.
pub enum Discovery {
    /// The writer has no place to add lines, or Caffeine has not answered yet.
    Idle,
    Pending,
    Answered(Suggestion),
    /// The solver timed out, aborted or could not be reached.
    Failed(String),
}

/// The writer's latest reply and whether the text has changed since.
pub struct Observed<'a> {
    pub reply: &'a Suggestion,
    pub stale: bool,
}

/// A text offered in place of the document's, which has work in it that
/// taking the offer would replace.
#[derive(Clone)]
pub struct Offer {
    /// What is offered, as a question about it names it.
    pub what: SharedString,
    name: SharedString,
    text: SharedString,
}

pub struct Document {
    name: SharedString,
    /// The offer waiting to be answered.
    offered: Option<Offer>,
    /// The text as the example of that name has it, when the name is an
    /// example's: the document is marked once its text differs.
    pristine: Option<&'static str>,
    source: SharedString,
    /// Counts changes of `source`, so a view can tell whether it is behind.
    revision: u64,
    stepping: steps::Stepping,
    /// The worker Caffeine runs in.
    module: Option<Rc<Module>>,
    discovery: Discovery,
    /// The reply for an older text, kept until a newer one arrives.
    outdated: Option<Suggestion>,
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
        let mut this = Self {
            name: SharedString::new(name),
            offered: None,
            pristine: examples::text(name),
            source: SharedString::new(source),
            revision: 0,
            stepping: steps::Stepping::default(),
            module: checker,
            discovery: Discovery::Idle,
            outdated: None,
            solver: Solver::default(),
            _discover: None,
            place: place::Place::default(),
        };
        this.step_anew(Duration::ZERO, cx);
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

    /// Whether replacing the text would lose nothing: it is empty, or an
    /// example just as the language has it.
    fn spare(&self) -> bool {
        self.source.trim().is_empty() || self.pristine == Some(self.source.as_ref())
    }

    /// Put a named text in place of the document's. When that would lose
    /// work it is not done yet: the offer waits for `answer`.
    pub fn offer(&mut self, what: &str, name: &str, text: SharedString, cx: &mut Context<Self>) {
        if self.spare() || text == self.source {
            self.offered = None;
            self.load(name, text, cx);
        } else {
            let (what, name) = (SharedString::new(what), SharedString::new(name));
            self.offered = Some(Offer { what, name, text });
        }
        cx.notify();
    }

    pub fn offered(&self) -> Option<&Offer> {
        self.offered.as_ref()
    }

    /// Take the waiting offer or turn it down. The text it replaces is
    /// first kept where `storage::replaced` finds it; in a Source view,
    /// undo brings it back as well.
    pub fn answer(&mut self, take: bool, cx: &mut Context<Self>) {
        let Some(offer) = self.offered.take() else {
            return;
        };
        if take {
            if !storage::keep_replaced(&self.name, &self.source) {
                let refused = "studio-ui: the replaced text was not kept: the browser refused it";
                web_sys::console::error_1(&refused.into());
            }
            self.load(&offer.name, offer.text, cx);
        }
        cx.notify();
    }

    /// Replace the text with one that has a name of its own. The name stays
    /// until another such text is loaded, whatever is edited meanwhile.
    pub fn load(&mut self, name: &str, source: SharedString, cx: &mut Context<Self>) {
        if self.name.as_ref() != name {
            self.name = SharedString::new(name);
            cx.notify();
        }
        self.pristine = examples::text(name);
        self.set_source(source, cx);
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
        self.step_anew(DEBOUNCE, cx);
    }

    /// The text and the revision it belongs to, which travel together.
    fn text(&self) -> (SharedString, u64) {
        (self.source.clone(), self.revision)
    }
}
