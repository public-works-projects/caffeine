//! Kind icons: small bitmaps bundled as their authors drew them, 16 pixels
//! square, and shown pixel for pixel.
//!
//! The renderer samples images smoothly, so an icon is never stretched by
//! it. For a display of density two or more the pixels are repeated a whole
//! number of times here, and the result is drawn at exactly its own size in
//! device pixels.
//!
//! `Kind::file` is the one place that says which drawing stands for what.
//! The files and their licences are in `ui/assets/icons`.

use std::{cell::RefCell, collections::HashMap, sync::Arc};

use gpui_kit::{component::tooltip::Tooltip, prelude::*, *};
use image::{Frame, ImageFormat, RgbaImage};

/// The side of every icon, in the pixels it was drawn in.
const SIDE: u32 = 16;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    Premise,
    Induction,
    Use,
    Arithmetic,
    Statement,
    /// What the test of the arm the cursor is in says there.
    Guard,
    Goal,
    /// A statement still to be checked on the way to the goal.
    StatementGoal,
    /// A call that has to come out smaller.
    Decrease,
    Allowed,
    Spec,
    Postulate,
    Todo,
    Checked,
    Open,
    Rejected,
    /// Also what stands for a kind this file has no drawing for.
    Unknown,
    Example,
    /// How a page of suggestions was come by: by the language's own
    /// replay, or by asking the solver.
    ByCaffeine,
    BySolver,
}

macro_rules! file {
    ($set:literal, $name:literal) => {
        include_bytes!(concat!("../assets/icons/", $set, "/", $name, ".png"))
    };
}

impl Kind {
    /// The drawing for the kind.
    fn file(self) -> &'static [u8] {
        match self {
            Self::Premise => file!("sharpdevelop", "Icons.16x16.Parameter"),
            Self::Induction => file!("fugue", "arrow-repeat"),
            Self::Use => file!("sharpdevelop", "Icons.16x16.Reference"),
            Self::Arithmetic => file!("fugue", "calculator"),
            Self::Statement => file!("fugue", "tick-small"),
            Self::Guard => file!("fugue", "arrow-split"),
            Self::Goal | Self::StatementGoal => file!("fugue", "target"),
            Self::Decrease => file!("fugue", "hourglass"),
            Self::Allowed => file!("fugue", "book-open-text"),
            Self::Spec => file!("sharpdevelop", "Icons.16x16.Interface"),
            Self::Postulate => file!("fugue", "anchor"),
            Self::Todo => file!("fugue", "sticky-note-pin"),
            Self::Checked => file!("fugue", "tick"),
            Self::Open => file!("fugue", "status-offline"),
            Self::Rejected => file!("fugue", "cross"),
            Self::Unknown => file!("fugue", "question"),
            Self::Example => file!("fugue", "document"),
            Self::ByCaffeine => file!("fugue", "wrench"),
            Self::BySolver => file!("fugue", "gear"),
        }
    }

    /// What the tooltip calls the kind.
    fn name(self) -> &'static str {
        match self {
            Self::Premise => "premise",
            Self::Induction => "induction hypothesis",
            Self::Use => "use of a spec",
            Self::Arithmetic => "arithmetic fact",
            Self::Statement => "checked statement",
            Self::Guard => "guard of this arm",
            Self::Goal => "goal",
            Self::StatementGoal => "statement to check",
            Self::Decrease => "decrease a recursive use needs",
            Self::Allowed => "allowed spec",
            Self::Spec => "spec",
            Self::Postulate => "postulate",
            Self::Todo => "todo",
            Self::Checked => "checked",
            Self::Open => "open",
            Self::Rejected => "rejected",
            Self::Unknown => "unknown",
            Self::Example => "example",
            Self::ByCaffeine => "found by Caffeine, no Z3 call",
            Self::BySolver => "Z3 was asked",
        }
    }

    /// The kind of a fact in scope, by the word the language has for it.
    pub fn of_fact(kind: &str) -> Self {
        match kind {
            "premise" => Self::Premise,
            "induction" => Self::Induction,
            "use" => Self::Use,
            "arithmetic" => Self::Arithmetic,
            "statement" => Self::Statement,
            "guard" => Self::Guard,
            _ => Self::Unknown,
        }
    }

    /// The kind of an outstanding goal, likewise.
    pub fn of_goal(kind: &str) -> Self {
        match kind {
            "goal" => Self::Goal,
            "statement" => Self::StatementGoal,
            "decrease" => Self::Decrease,
            _ => Self::Unknown,
        }
    }
}

thread_local! {
    /// Each drawing at each whole factor it has been asked for.
    static DRAWN: RefCell<HashMap<(Kind, u32), Arc<RenderImage>>> = RefCell::default();
}

/// The drawing with every pixel repeated `factor` times each way, in the
/// byte order the renderer takes. `None` if the file is not a picture.
fn drawn(kind: Kind, factor: u32) -> Option<Arc<RenderImage>> {
    if let Some(image) = DRAWN.with_borrow(|drawn| drawn.get(&(kind, factor)).cloned()) {
        return Some(image);
    }
    let source = image::load_from_memory_with_format(kind.file(), ImageFormat::Png).ok()?;
    let source = source.into_rgba8();
    let mut scaled =
        RgbaImage::from_fn(source.width() * factor, source.height() * factor, |x, y| {
            *source.get_pixel(x / factor, y / factor)
        });
    for pixel in scaled.pixels_mut() {
        pixel.0.swap(0, 2);
    }
    let image = Arc::new(RenderImage::new(vec![Frame::new(scaled)]));
    DRAWN.with_borrow_mut(|drawn| drawn.insert((kind, factor), image.clone()));
    Some(image)
}

/// The icon in a box 16 pixels square that a row of small text has room
/// for, with a tooltip naming the kind, or `named` when the kind is one
/// this file has no word for.
pub fn icon(id: impl Into<ElementId>, kind: Kind, window: &Window) -> Stateful<Div> {
    named(id, kind, kind.name(), window)
}

pub fn named(
    id: impl Into<ElementId>,
    kind: Kind,
    name: impl Into<SharedString>,
    window: &Window,
) -> Stateful<Div> {
    let density = window.scale_factor();
    let factor = (density.floor() as u32).max(1);
    // Exactly the drawing's own size in device pixels.
    let side = px((SIDE * factor) as f32 / density);
    let name: SharedString = name.into();
    div()
        .id(id)
        .flex_none()
        .size(px(SIDE as f32))
        .mt(px(1.))
        .children(drawn(kind, factor).map(|image| img(image).size(side)))
        .tooltip(move |window, cx| Tooltip::new(name.clone()).build(window, cx))
}
