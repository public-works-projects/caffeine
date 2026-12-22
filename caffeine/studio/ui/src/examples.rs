//! The language's own examples, bundled from its `examples` directory when
//! the interface is built. Studio keeps no copy of them.

use gpui_kit::{App, Entity};
use web_sys::console;

use crate::document::Document;

/// What the studio opens on when nothing was kept, and Alt+Shift+E loads.
pub const FIRST: usize = 0;

/// Name and text, in the order of the menu.
pub const ALL: [(&str, &str); 6] = [
    ("twice", include_str!("../../../examples/twice.caf")),
    ("mutual", include_str!("../../../examples/mutual.caf")),
    ("evalAgree", include_str!("../../../examples/evalAgree.caf")),
    (
        "evalAgree (open)",
        include_str!("../../../examples/evalAgree.open.caf"),
    ),
    (
        "arithmetic",
        include_str!("../../../examples/arithmetic.caf"),
    ),
    (
        "arithmetic (open)",
        include_str!("../../../examples/arithmetic.open.caf"),
    ),
];

/// Put an example in place of the text. Every Source view takes it as one
/// edit, so undo there brings the replaced text back.
pub fn load(document: &Entity<Document>, example: usize, cx: &mut App) {
    let Some((name, text)) = ALL.get(example) else {
        return;
    };
    document.update(cx, |document, cx| document.set_source((*text).into(), cx));
    console::log_1(&format!("studio-ui: example loaded: {name}").into());
}
