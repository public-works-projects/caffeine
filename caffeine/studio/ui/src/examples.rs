//! The language's own examples, bundled from its `examples` directory when
//! the interface is built. Studio keeps no copy of them.

use gpui_kit::{App, Entity};
use web_sys::console;

use crate::document::Document;

/// What the studio opens on when nothing was kept, and Alt+Shift+E loads.
pub const FIRST: usize = 0;

macro_rules! example {
    ($name:literal, $file:literal) => {
        (
            $name,
            $file,
            include_str!(concat!("../../../examples/", $file)),
        )
    };
}

/// Name, file name and text, in the order of the menu.
pub const ALL: [(&str, &str, &str); 16] = [
    example!("twice", "twice.caf"),
    example!("mutual", "mutual.caf"),
    example!("evalAgree", "evalAgree.caf"),
    example!("evalAgree (open)", "evalAgree.open.caf"),
    example!("arithmetic", "arithmetic.caf"),
    example!("arithmetic (open)", "arithmetic.open.caf"),
    example!("swap", "swap.caf"),
    example!("swap (open)", "swap.open.caf"),
    example!("segments (close P and a dot)", "segments.caf"),
    example!("count up", "count_up.caf"),
    example!("choice", "choice.caf"),
    example!("conditional", "conditional.caf"),
    example!("ordered", "ordered.caf"),
    example!("compare", "compare.caf"),
    example!("sort parameters", "polymorphic.caf"),
    example!("rose tree", "rose.caf"),
];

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
