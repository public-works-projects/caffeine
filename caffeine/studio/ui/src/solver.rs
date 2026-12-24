//! The disposable worker in which the Steps writer asks Z3 for proof lines.
//!
//! It is separate from the checker's worker, so a long query never delays
//! checking or highlighting, and terminating it is how a query is cancelled.

use std::{cell::RefCell, time::Duration};

use futures::channel::oneshot;

use crate::module::{Ask, Module, Outcome, SOLVER};

/// A query that has not answered after this long is stopped with its worker.
pub const SOLVE_TIMEOUT: Duration = Duration::from_secs(20);

#[derive(Default)]
pub struct Solver {
    /// Started on first use and kept while it stays healthy.
    module: RefCell<Option<Module>>,
}

impl Solver {
    /// Ask the Steps writer for the lines `source` still needs.
    pub fn write_steps(&self, source: &str) -> oneshot::Receiver<Outcome> {
        self.request(Ask::SuggestSteps, source)
    }

    fn request(&self, ask: Ask, source: &str) -> oneshot::Receiver<Outcome> {
        let mut module = self.module.borrow_mut();
        if module.is_none() {
            *module = Module::start(SOLVER).ok();
        }
        match module.as_ref() {
            Some(module) => module.request(ask, source),
            None => {
                let (sender, receiver) = oneshot::channel();
                let _ = sender.send(Err("the solver worker could not be started".to_owned()));
                receiver
            }
        }
    }

    /// Terminate the worker: its query is cancelled, or its module is no
    /// longer to be trusted. The next request starts a fresh one.
    pub fn discard(&self) {
        self.module.borrow_mut().take();
    }
}
