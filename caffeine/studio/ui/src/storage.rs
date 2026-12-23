//! The saved layout and the document's text, in the browser's localStorage.

use gpui_kit::base::dock::DockAreaState;
use serde_json::{Value, json};

const KEY: &str = "caffeine-studio.layout";

/// Bump when the stored shape changes; a value written under another schema
/// is discarded rather than read.
const SCHEMA: u64 = 2;

/// Where the document's text is kept, with its own schema number.
const TEXT_KEY: &str = "caffeine-studio.document";
const TEXT_SCHEMA: u64 = 2;
/// The schema of texts written before the language's forms changed. Such a
/// text is still opened, and its reader told.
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

/// The document's text as it was last kept, if any was, whether it was kept
/// before the language's forms changed, and its name if one was kept.
pub fn load_text() -> Option<(String, bool, Option<String>)> {
    let text = storage()?.get_item(TEXT_KEY).ok()??;
    let stored: Value = serde_json::from_str(&text).ok()?;
    let old = match stored["schema"].as_u64()? {
        TEXT_SCHEMA => false,
        OLD_FORMS_SCHEMA => true,
        _ => return None,
    };
    let name = stored["name"].as_str().map(str::to_owned);
    Some((stored["text"].as_str()?.to_owned(), old, name))
}

/// Keep the document's text and name. False when the browser refused it.
pub fn save_text(name: &str, text: &str) -> bool {
    let stored = json!({ "schema": TEXT_SCHEMA, "name": name, "text": text });
    storage().is_some_and(|storage| storage.set_item(TEXT_KEY, &stored.to_string()).is_ok())
}

/// Where the checker chosen for each document is kept, by the document's name.
const CHECKERS_KEY: &str = "caffeine-studio.checkers";

fn checkers() -> Option<Value> {
    let text = storage()?.get_item(CHECKERS_KEY).ok()??;
    serde_json::from_str(&text).ok()
}

/// The word kept for the checker of the document called `name`.
pub fn checker(name: &str) -> Option<String> {
    checkers()?.get(name)?.as_str().map(str::to_owned)
}

/// Keep `word` as the checker of the document called `name`.
pub fn keep_checker(name: &str, word: &str) {
    let mut kept = checkers().filter(Value::is_object).unwrap_or(json!({}));
    kept[name] = word.into();
    if let Some(storage) = storage() {
        let _ = storage.set_item(CHECKERS_KEY, &kept.to_string());
    }
}
