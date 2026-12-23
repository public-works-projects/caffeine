//! The language's own examples, bundled from its `examples` directory when
//! the interface is built. Studio keeps no copy of them.

use std::sync::LazyLock;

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
    Numbers,
    Data,
    /// Written for the Steps checker, which such an example opens with.
    Steps,
}

impl Topic {
    pub const ALL: [(Topic, &str); 6] = [
        (Topic::Basics, "Basics"),
        (Topic::Recursion, "Recursion"),
        (Topic::Arithmetic, "Integer arithmetic"),
        (Topic::Numbers, "Reals and words"),
        (Topic::Data, "Sorts and data"),
        (Topic::Steps, "Steps"),
    ];
}

/// Topic, name, file name and text.
type Example = (Topic, &'static str, &'static str, &'static str);

/// The examples for the Steps checker: every file of the language's
/// `examples/steps`, by name, as the build found them. Name, file name
/// and text.
const STEPS: &[(&str, &str, &str)] = include!(concat!(env!("OUT_DIR"), "/steps_examples.rs"));

/// Every example, in the order of the menu: the listed ones, then those
/// for Steps.
pub static ALL: LazyLock<Vec<Example>> = LazyLock::new(|| {
    let steps = STEPS.iter();
    let steps = steps.map(|&(name, file, text)| (Topic::Steps, name, file, text));
    LISTED.into_iter().chain(steps).collect()
});

/// The examples for the default checker, each put under its topic here.
const LISTED: [Example; 40] = [
    example!(Basics, "twice", "twice.caf"),
    example!(Basics, "twice (open)", "twice.open.caf"),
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
    example!(Basics, "sign", "sign.caf"),
    example!(Basics, "sign (open)", "sign.open.caf"),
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
    example!(Numbers, "real", "real.caf"),
    example!(Numbers, "real (open)", "real.open.caf"),
    example!(Numbers, "real square", "real_square.caf"),
    example!(Numbers, "real square (open)", "real_square.open.caf"),
    example!(Numbers, "mixed", "mixed.caf"),
    example!(Numbers, "mixed (open)", "mixed.open.caf"),
    example!(Numbers, "mixed cut", "mixed_cut.caf"),
    example!(Numbers, "mixed cut (open)", "mixed_cut.open.caf"),
    example!(Numbers, "word", "word.caf"),
    example!(Numbers, "word (open)", "word.open.caf"),
    example!(Data, "sort parameters", "polymorphic.caf"),
    example!(Data, "rose tree", "rose.caf"),
];

/// Whether `file` is an example written for the Steps checker.
pub fn for_steps(file: &str) -> bool {
    let found = ALL.iter().find(|(_, _, name, _)| *name == file);
    found.is_some_and(|(topic, _, _, _)| *topic == Topic::Steps)
}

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
