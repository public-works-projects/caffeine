//! The language's own examples, bundled from its `examples` directory when
//! the interface is built. Studio keeps no copy of them.

use gpui_kit::{App, Entity};
use web_sys::console;

use crate::document::Document;

/// What the studio opens on when nothing was kept, and Alt+Shift+E loads.
pub const FIRST: usize = 0;

macro_rules! example {
    ($topic:ident, $name:literal, $file:literal) => {
        (
            Topic::$topic,
            $name,
            $file,
            include_str!(concat!("../../../examples/", $file)),
        )
    };
}

/// What an example is mostly about: the menu lists the examples of each
/// topic together.
#[derive(Clone, Copy, PartialEq)]
pub enum Topic {
    Basics,
    Recursion,
    Arithmetic,
    Data,
}

impl Topic {
    pub const ALL: [(Topic, &str); 4] = [
        (Topic::Basics, "Basics"),
        (Topic::Recursion, "Recursion"),
        (Topic::Arithmetic, "Arithmetic"),
        (Topic::Data, "Sorts and data"),
    ];
}

/// Topic, name, file name and text, in the order of the menu.
pub const ALL: [(Topic, &str, &str, &str); 29] = [
    example!(Basics, "twice", "twice.caf"),
    example!(Recursion, "mutual", "mutual.caf"),
    example!(Basics, "evalAgree", "evalAgree.caf"),
    example!(Basics, "evalAgree (open)", "evalAgree.open.caf"),
    example!(Arithmetic, "arithmetic", "arithmetic.caf"),
    example!(Arithmetic, "arithmetic (open)", "arithmetic.open.caf"),
    example!(Recursion, "swap", "swap.caf"),
    example!(Recursion, "swap (open)", "swap.open.caf"),
    example!(Basics, "segments (close P and a dot)", "segments.caf"),
    example!(Recursion, "count up", "count_up.caf"),
    example!(Recursion, "choice", "choice.caf"),
    example!(Basics, "conditional", "conditional.caf"),
    example!(Basics, "ordered", "ordered.caf"),
    example!(Basics, "compare", "compare.caf"),
    example!(Arithmetic, "integer cut (open)", "integer_cut.open.caf"),
    example!(Arithmetic, "derived bound (open)", "derived_bound.open.caf"),
    example!(Arithmetic, "parity (open)", "parity.open.caf"),
    example!(Arithmetic, "polynomial", "polynomial.caf"),
    example!(Arithmetic, "polynomial (open)", "polynomial.open.caf"),
    example!(Arithmetic, "conventions", "conventions.caf"),
    example!(Arithmetic, "conventions (open)", "conventions.open.caf"),
    example!(Arithmetic, "euclidean", "euclidean.caf"),
    example!(Arithmetic, "euclidean (open)", "euclidean.open.caf"),
    example!(Arithmetic, "signed divisor", "signed_divisor.caf"),
    example!(
        Arithmetic,
        "signed divisor (open)",
        "signed_divisor.open.caf"
    ),
    example!(Arithmetic, "real (provisional spelling)", "real.caf"),
    example!(
        Arithmetic,
        "real (open) (provisional spelling)",
        "real.open.caf"
    ),
    example!(Data, "sort parameters", "polymorphic.caf"),
    example!(Data, "rose tree", "rose.caf"),
];

/// The text of the example kept in `file`, as it is bundled.
pub fn text(file: &str) -> Option<&'static str> {
    let found = ALL.iter().find(|(_, _, name, _)| *name == file);
    found.map(|(_, _, _, text)| *text)
}

/// Put an example in place of the text, under its file's name. Every Source
/// view takes it as one edit, so undo there brings the replaced text back.
pub fn load(document: &Entity<Document>, example: usize, cx: &mut App) {
    let Some((_, name, file, text)) = ALL.get(example) else {
        return;
    };
    document.update(cx, |document, cx| document.load(file, (*text).into(), cx));
    console::log_1(&format!("studio-ui: example loaded: {name}").into());
}
