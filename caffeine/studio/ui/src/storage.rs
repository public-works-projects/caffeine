//! The saved layout and the document's text, in the browser's localStorage.

use std::cell::RefCell;

use gpui_kit::{SharedString, base::dock::DockAreaState};
use serde_json::{Value, json};
use wasm_bindgen::{JsCast, closure::Closure};

const KEY: &str = "caffeine-studio.layout";

/// Bump when the stored shape changes; a value written under another schema
/// is discarded rather than read.
const SCHEMA: u64 = 2;

/// Where the document's text is kept, with its own schema number.
const TEXT_KEY: &str = "caffeine-studio.document";
const TEXT_SCHEMA: u64 = 2;
/// The schema of texts written before the language's forms changed. Such a
/// text is still opened.
const OLD_FORMS_SCHEMA: u64 = 1;

fn storage() -> Option<web_sys::Storage> {
    web_sys::window()?.local_storage().ok()?
}

pub fn load() -> Option<DockAreaState> {
    let text = storage()?.get_item(KEY).ok()??;
    let stored: Value = serde_json::from_str(&text).ok()?;
    if stored["schema"].as_u64() != Some(SCHEMA) {
        return None;
    }
    serde_json::from_value(stored["layout"].clone()).ok()
}

pub fn save(layout: &DockAreaState) {
    let stored = json!({ "schema": SCHEMA, "layout": layout });
    if let Some(storage) = storage() {
        let _ = storage.set_item(KEY, &stored.to_string());
    }
}

pub fn clear() {
    if let Some(storage) = storage() {
        let _ = storage.remove_item(KEY);
    }
}

/// The document's text as it was last kept, if any was, and its name if
/// one was kept.
pub fn load_text() -> Option<(String, Option<String>)> {
    read(&stored_text()?)
}

/// The document exactly as storage has it.
fn stored_text() -> Option<String> {
    storage()?.get_item(TEXT_KEY).ok()?
}

fn read(text: &str) -> Option<(String, Option<String>)> {
    let stored: Value = serde_json::from_str(text).ok()?;
    if ![TEXT_SCHEMA, OLD_FORMS_SCHEMA].contains(&stored["schema"].as_u64()?) {
        return None;
    }
    let name = stored["name"].as_str().map(str::to_owned);
    Some((stored["text"].as_str()?.to_owned(), name))
}

/// A name and a text.
type Named = (SharedString, SharedString);

/// What became of an attempt to keep the document.
#[derive(Clone, Copy, PartialEq)]
pub enum Kept {
    /// Storage already had it.
    Same,
    Saved,
    /// The browser would not store it.
    Refused,
    /// Storage holds a document this page did not put there and has not
    /// read: another page wrote it. Nothing is written over it.
    Elsewhere,
}

/// Keeps the document in storage for one page, and notices when another
/// page has written there since.
pub struct Keeper {
    state: RefCell<Keeping>,
}

struct Keeping {
    /// The stored document as this page last read or wrote it.
    seen: Option<String>,
    /// What storage holds of this page's, or what the page opened on.
    kept: Named,
    /// The document as it stands.
    wanted: Named,
}

impl Keeper {
    pub fn new(name: &str, text: &str) -> Self {
        let opened: Named = (SharedString::new(name), SharedString::new(text));
        Self {
            state: RefCell::new(Keeping {
                seen: stored_text(),
                kept: opened.clone(),
                wanted: opened,
            }),
        }
    }

    /// The document as it now stands, to be kept.
    pub fn want(&self, name: &SharedString, text: &SharedString) {
        self.state.borrow_mut().wanted = (name.clone(), text.clone());
    }

    /// Write the document if it is not what storage has, unless another
    /// page has written there.
    pub fn keep(&self) -> Kept {
        self.write(false)
    }

    /// Write the document over whatever another page has put there.
    pub fn insist(&self) -> Kept {
        self.write(true)
    }

    fn write(&self, over: bool) -> Kept {
        let mut state = self.state.borrow_mut();
        let stored = stored_text();
        if !over && stored.is_some() && stored != state.seen {
            return Kept::Elsewhere;
        }
        if !over && state.wanted == state.kept {
            return Kept::Same;
        }
        let (name, text) = state.wanted.clone();
        let written = json!({ "schema": TEXT_SCHEMA, "name": name, "text": text }).to_string();
        let saved = storage().is_some_and(|storage| storage.set_item(TEXT_KEY, &written).is_ok());
        if !saved {
            return Kept::Refused;
        }
        state.seen = Some(written);
        state.kept = (name, text);
        Kept::Saved
    }

    /// Take what another page has stored as this page's document: its
    /// text and name.
    pub fn adopt(&self) -> Option<(String, Option<String>)> {
        let stored = stored_text()?;
        let (text, name) = read(&stored)?;
        let mut state = self.state.borrow_mut();
        state.seen = Some(stored);
        // What is kept is theirs: the document, once it has their text,
        // is not written again.
        let named = name.as_deref().unwrap_or_default();
        state.kept = (SharedString::new(named), SharedString::new(text.as_str()));
        Some((text, name))
    }
}

/// Call `hidden` when the page is hidden or left, which is the last moment
/// a page is sure to be told of. It lasts as long as the page.
pub fn on_hidden(hidden: impl FnMut() + 'static) {
    let hidden = Closure::<dyn FnMut()>::new(hidden);
    let Some(window) = web_sys::window() else {
        return;
    };
    let listener = hidden.as_ref().unchecked_ref();
    let _ = window.add_event_listener_with_callback("pagehide", listener);
    if let Some(document) = window.document() {
        let _ = document.add_event_listener_with_callback("visibilitychange", listener);
    }
    hidden.forget();
}

/// Where a text that another replaced is kept, so that it can be brought
/// back after the page's own undo is gone.
const REPLACED_KEY: &str = "caffeine-studio.replaced";

/// Keep a text that is about to be replaced. False when the browser
/// refused it.
pub fn keep_replaced(name: &str, text: &str) -> bool {
    let stored = json!({ "schema": TEXT_SCHEMA, "name": name, "text": text });
    storage().is_some_and(|storage| storage.set_item(REPLACED_KEY, &stored.to_string()).is_ok())
}

/// The text that was last replaced, and its name.
pub fn replaced() -> Option<(String, String)> {
    let (text, name) = read(&storage()?.get_item(REPLACED_KEY).ok()??)?;
    Some((text, name?))
}

/// Where a choice of checker was once kept for each document. There is
/// one checker now, and nothing is kept of the choice.
const CHECKERS_KEY: &str = "caffeine-studio.checkers";

pub fn forget_checkers() {
    if let Some(storage) = storage() {
        let _ = storage.remove_item(CHECKERS_KEY);
    }
}
