//! The language's own examples, bundled from its `examples/steps`
//! directory when the interface is built. Studio keeps no copy of them.

use gpui_kit::{App, Entity};
use web_sys::console;

use crate::document::Document;

/// Name, file name and text.
type Example = (&'static str, &'static str, &'static str);

/// Every example, in the order of the menu: every file of the language's
/// `examples/steps`, by name, as the build found them.
pub const ALL: &[Example] = include!(concat!(env!("OUT_DIR"), "/steps_examples.rs"));

/// What the studio opens on when nothing was kept, and Alt+Shift+E loads.
const FIRST: &str = "twice";

/// Where the first example is in the list.
pub fn first() -> usize {
    let found = ALL.iter().position(|(name, _, _)| *name == FIRST);
    found.unwrap_or(0)
}

/// The text of the example kept in `file`, as it is bundled.
pub fn text(file: &str) -> Option<&'static str> {
    let found = ALL.iter().find(|(_, name, _)| *name == file);
    found.map(|(_, _, text)| *text)
}

/// Put an example in place of the text, under its file's name. Every Source
/// view takes it as one edit, so undo there brings the replaced text back.
pub fn load(document: &Entity<Document>, example: usize, cx: &mut App) {
    let Some((name, file, text)) = ALL.get(example) else {
        return;
    };
    document.update(cx, |document, cx| document.load(file, (*text).into(), cx));
    console::log_1(&format!("studio-ui: example loaded: {name}").into());
}
