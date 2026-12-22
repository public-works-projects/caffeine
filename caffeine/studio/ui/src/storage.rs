//! The saved layout, in the browser's localStorage.

use gpui_kit::base::dock::DockAreaState;
use serde_json::{Value, json};

const KEY: &str = "caffeine-studio.layout";

/// Bump when the stored shape changes; a value written under another schema
/// is discarded rather than read.
const SCHEMA: u64 = 1;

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
