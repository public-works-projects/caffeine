//! The Web Worker that hosts the Caffeine module, seen from the interface.

use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
    rc::Rc,
};

use futures::channel::oneshot;
use js_sys::{Object, Reflect};
use wasm_bindgen::{JsCast, JsValue, closure::Closure};
use web_sys::{ErrorEvent, MessageEvent, Worker, WorkerOptions, WorkerType, console};

/// The worker's reply JSON for one request, or why there is none.
pub type Outcome = Result<String, String>;

/// Requests awaiting a reply, by id. Dropping a receiver abandons its request.
type Pending = Rc<RefCell<HashMap<u32, oneshot::Sender<Outcome>>>>;

/// The entries of the Caffeine module.
#[derive(Clone, Copy)]
pub enum Ask {
    Check,
    Tokens,
}

impl Ask {
    fn kind(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Tokens => "tokens",
        }
    }
}

pub struct Checker {
    worker: Worker,
    pending: Pending,
    next_id: Cell<u32>,
    _on_message: Closure<dyn FnMut(MessageEvent)>,
    _on_error: Closure<dyn FnMut(ErrorEvent)>,
}

impl Checker {
    /// Start `worker.js` as a module worker.
    pub fn start() -> Result<Self, JsValue> {
        let options = WorkerOptions::new();
        options.set_type(WorkerType::Module);
        let worker = Worker::new_with_options("./worker.js", &options)?;
        let pending = Pending::default();

        let waiting = pending.clone();
        let on_message = Closure::new(move |event: MessageEvent| deliver(&waiting, &event.data()));
        worker.set_onmessage(Some(on_message.as_ref().unchecked_ref()));

        let waiting = pending.clone();
        let on_error = Closure::new(move |event: ErrorEvent| {
            let message = format!("worker failed: {}", event.message());
            console::error_1(&message.as_str().into());
            for (_, sender) in waiting.borrow_mut().drain() {
                let _ = sender.send(Err(message.clone()));
            }
        });
        worker.set_onerror(Some(on_error.as_ref().unchecked_ref()));

        Ok(Self {
            worker,
            pending,
            next_id: Cell::new(1),
            _on_message: on_message,
            _on_error: on_error,
        })
    }

    /// Send `source` to one entry of the module; the receiver yields its reply.
    pub fn request(&self, ask: Ask, source: &str) -> oneshot::Receiver<Outcome> {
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
        match self.post(id, ask, source) {
            Ok(()) => {
                self.pending.borrow_mut().insert(id, sender);
            }
            Err(err) => {
                let _ = sender.send(Err(format!("could not reach the worker: {err:?}")));
            }
        }
        receiver
    }

    fn post(&self, id: u32, ask: Ask, source: &str) -> Result<(), JsValue> {
        let message = Object::new();
        Reflect::set(&message, &"id".into(), &id.into())?;
        Reflect::set(&message, &"kind".into(), &ask.kind().into())?;
        Reflect::set(&message, &"source".into(), &source.into())?;
        self.worker.post_message(&message)
    }
}

impl Drop for Checker {
    fn drop(&mut self) {
        self.worker.terminate();
    }
}

fn field(message: &JsValue, name: &str) -> Option<JsValue> {
    Reflect::get(message, &name.into())
        .ok()
        .filter(|value| !value.is_undefined())
}

/// Hand a worker message to whoever asked for it.
fn deliver(pending: &Pending, message: &JsValue) {
    if field(message, "ready").is_some() {
        console::log_1(&"studio-ui: worker reports the Caffeine module is loaded".into());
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
    console::log_1(&format!("studio-ui: reply {id} {shown}").into());
    // The receiver is gone when newer text has superseded this request.
    let _ = sender.send(outcome);
}
