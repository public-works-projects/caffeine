//! A Web Worker hosting one Caffeine module, seen from the interface.

use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
    rc::Rc,
};

use futures::channel::oneshot;
use js_sys::{Object, Reflect};
use wasm_bindgen::{JsCast, JsValue, closure::Closure};
use web_sys::{Event, MessageEvent, Worker, WorkerOptions, WorkerType, console};

/// The worker's reply JSON for one request, or why there is none.
pub type Outcome = Result<String, String>;

/// Requests awaiting a reply, by id. Dropping a receiver abandons its request.
type Pending = Rc<RefCell<HashMap<u32, oneshot::Sender<Outcome>>>>;

/// The module that answers every keystroke.
pub const CHECKER: &str = "checker";
/// The module with Z3 linked in.
pub const SOLVER: &str = "solver";

/// The entries of the modules: the solver has `SuggestSteps`, the checker
/// the rest.
#[derive(Clone, Copy)]
pub enum Ask {
    /// The Steps checker, about the text and one place in it.
    Steps,
    /// The tokens of a text the Steps checker is to read.
    StepsTokens,
    /// The Steps writer, which asks Z3 for the lines of an open proof.
    SuggestSteps,
}

impl Ask {
    fn kind(self) -> &'static str {
        match self {
            Self::Steps => "steps",
            Self::StepsTokens => "steps_tokens",
            Self::SuggestSteps => "suggest_steps",
        }
    }
}

pub struct Module {
    name: &'static str,
    worker: RefCell<Worker>,
    pending: Pending,
    next_id: Cell<u32>,
    /// The worker reported an error: it may never have loaded, and is not
    /// asked again. The next request starts another in its place.
    failed: Rc<Cell<bool>>,
    on_message: Closure<dyn FnMut(MessageEvent)>,
    on_error: Closure<dyn FnMut(Event)>,
}

/// What a request is told when its worker fails before answering.
const LOST: &str = "its worker could not be loaded or has stopped";

impl Module {
    /// Start `worker.js` as a module worker; its name tells it what to load.
    pub fn start(name: &'static str) -> Result<Self, JsValue> {
        let pending = Pending::default();
        let waiting = pending.clone();
        let on_message =
            Closure::new(move |event: MessageEvent| deliver(name, &waiting, &event.data()));

        let failed = Rc::new(Cell::new(false));
        let (waiting, lost) = (pending.clone(), failed.clone());
        // A worker whose script did not load reports a bare event, one
        // that threw an event with a message.
        let on_error = Closure::new(move |event: Event| {
            let said = field(&event, "message").and_then(|message| message.as_string());
            let said = said.unwrap_or_else(|| "no script was loaded".to_owned());
            console::error_1(&format!("{name} worker failed: {said}").into());
            lost.set(true);
            for (_, sender) in waiting.borrow_mut().drain() {
                let _ = sender.send(Err(LOST.to_owned()));
            }
        });
        let worker = RefCell::new(Self::worker(name, &on_message, &on_error)?);
        Ok(Self {
            name,
            worker,
            pending,
            next_id: Cell::new(1),
            failed,
            on_message,
            on_error,
        })
    }

    fn worker(
        name: &str,
        on_message: &Closure<dyn FnMut(MessageEvent)>,
        on_error: &Closure<dyn FnMut(Event)>,
    ) -> Result<Worker, JsValue> {
        let options = WorkerOptions::new();
        options.set_type(WorkerType::Module);
        options.set_name(name);
        let worker = Worker::new_with_options("./worker.js", &options)?;
        worker.set_onmessage(Some(on_message.as_ref().unchecked_ref()));
        worker.set_onerror(Some(on_error.as_ref().unchecked_ref()));
        Ok(worker)
    }

    /// Stop the worker, whatever it is doing. Every request still waiting
    /// is told it was lost, and the next one starts another worker.
    pub fn stop(&self) {
        self.worker.borrow().terminate();
        self.failed.set(true);
        for (_, sender) in self.pending.borrow_mut().drain() {
            let _ = sender.send(Err(LOST.to_owned()));
        }
        console::log_1(&format!("studio-ui: {} worker stopped", self.name).into());
    }

    /// Put a new worker in place of one that failed or was stopped.
    fn renew(&self) {
        self.worker.borrow().terminate();
        if let Ok(worker) = Self::worker(self.name, &self.on_message, &self.on_error) {
            self.worker.replace(worker);
            self.failed.set(false);
            console::log_1(&format!("studio-ui: {} worker started again", self.name).into());
        }
    }

    /// Send `source` to one entry of the module; the receiver yields its reply.
    pub fn request(&self, ask: Ask, source: &str) -> oneshot::Receiver<Outcome> {
        self.request_at(ask, source, None)
    }

    /// The same, about the place at byte `offset` of `source`.
    pub fn request_at(
        &self,
        ask: Ask,
        source: &str,
        offset: Option<usize>,
    ) -> oneshot::Receiver<Outcome> {
        if self.failed.get() {
            self.renew();
        }
        let id = self.next_id.replace(self.next_id.get().wrapping_add(1));
        let (sender, receiver) = oneshot::channel();
        console::log_1(
            &format!(
                "studio-ui: {} request {id} ({} bytes)",
                ask.kind(),
                source.len()
            )
            .into(),
        );
        match self.post(id, ask, source, offset) {
            Ok(()) => {
                self.pending.borrow_mut().insert(id, sender);
            }
            Err(err) => {
                let _ = sender.send(Err(format!("could not reach the worker: {err:?}")));
            }
        }
        receiver
    }

    fn post(&self, id: u32, ask: Ask, source: &str, offset: Option<usize>) -> Result<(), JsValue> {
        let message = Object::new();
        Reflect::set(&message, &"id".into(), &id.into())?;
        Reflect::set(&message, &"kind".into(), &ask.kind().into())?;
        Reflect::set(&message, &"source".into(), &source.into())?;
        if let Some(offset) = offset {
            Reflect::set(&message, &"offset".into(), &(offset as u32).into())?;
        }
        self.worker.borrow().post_message(&message)
    }
}

/// Dropping the client terminates the worker, whatever it is computing, and
/// with it every request still waiting.
impl Drop for Module {
    fn drop(&mut self) {
        self.worker.borrow().terminate();
        console::log_1(&format!("studio-ui: {} worker terminated", self.name).into());
    }
}

fn field(message: &JsValue, name: &str) -> Option<JsValue> {
    Reflect::get(message, &name.into())
        .ok()
        .filter(|value| !value.is_undefined())
}

/// Hand a worker message to whoever asked for it.
fn deliver(name: &str, pending: &Pending, message: &JsValue) {
    if field(message, "ready").is_some() {
        console::log_1(&format!("studio-ui: worker reports the {name} module is loaded").into());
        return;
    }
    let Some(id) = field(message, "id").and_then(|id| id.as_f64()) else {
        return;
    };
    let Some(sender) = pending.borrow_mut().remove(&(id as u32)) else {
        return;
    };
    let outcome = match field(message, "reply").and_then(|reply| reply.as_string()) {
        Some(json) => Ok(json),
        None => Err(field(message, "failure")
            .and_then(|failure| failure.as_string())
            .unwrap_or_else(|| "the worker sent no reply".to_owned())),
    };
    let shown: String = outcome
        .as_deref()
        .unwrap_or("failure")
        .chars()
        .take(400)
        .collect();
    console::log_1(&format!("studio-ui: {name} reply {id} {shown}").into());
    // The receiver is gone when newer text has superseded this request.
    let _ = sender.send(outcome);
}
