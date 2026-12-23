//! Kind icons: small bitmaps bundled as their authors drew them, 16 pixels
//! square, and shown pixel for pixel.
//!
//! The renderer samples images smoothly, so an icon is never stretched by
//! it. For a display of density two or more the pixels are repeated a whole
//! number of times here, and the result is drawn at exactly its own size in
//! device pixels.
//!
//! `Kind::file` is the one place that says which drawing stands for what,
//! and `Kind::drawing` which kinds have a second drawing laid over theirs.
//! The two are put together here, pixel on pixel, and no file is changed.
//! The files and their licences are in `ui/assets/icons`.

use std::{cell::RefCell, collections::HashMap, sync::Arc};

use gpui_kit::{component::tooltip::Tooltip, prelude::*, *};
use image::{Frame, ImageFormat, RgbaImage, imageops};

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
    /// The states of a proof: finished, begun and still open, and not
    /// begun at all.
    Proved,
    Unfinished,
    Todo,
    Postulate,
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

/// A drawing laid over another, and how far right and down it is moved.
type Over = (&'static [u8], (i64, i64));

/// How a kind is drawn: a file, what is laid over it, and whether the
/// colours of the file are inverted.
struct Drawing {
    base: &'static [u8],
    over: Option<Over>,
    inverted: bool,
}

impl Kind {
    /// The drawing for the kind, and for some a second drawing laid over
    /// it, moved by whole pixels right and down from where its author
    /// placed it in the square.
    ///
    /// A drawing made in black for a light ground is shown with its
    /// colours inverted, and only its colours: what is see-through stays
    /// as see-through as it was.
    fn drawing(self) -> Drawing {
        let over: Option<Over> = match self {
            // In the middle the tick hides the seal; here it sits on the
            // lower right corner.
            Self::Proved => Some((file!("fugue", "tick-small"), (4, 4))),
            _ => None,
        };
        Drawing {
            base: self.file(),
            over,
            inverted: matches!(self, Self::Arithmetic),
        }
    }

    /// The one place that says which drawing stands for what.
    fn file(self) -> &'static [u8] {
        match self {
            Self::Premise => file!("sharpdevelop", "Icons.16x16.Parameter"),
            Self::Induction => file!("fugue", "arrow-repeat"),
            Self::Use => file!("sharpdevelop", "Icons.16x16.Reference"),
            Self::Arithmetic => file!("fugue", "edit-mathematics"),
            Self::Statement => file!("fugue", "tick-small"),
            Self::Guard => file!("fugue", "arrow-split"),
            Self::Goal | Self::StatementGoal => file!("fugue", "target"),
            Self::Decrease => file!("fugue", "counter"),
            Self::Allowed => file!("fugue", "book-open-text"),
            Self::Proved => file!("fugue", "certificate"),
            Self::Unfinished => file!("fugue", "sticky-note--pencil"),
            Self::Todo => file!("fugue", "sticky-note"),
            Self::Postulate => file!("fugue", "church"),
            Self::Checked => file!("fugue", "tick-circle"),
            Self::Open => file!("fugue", "status-offline"),
            Self::Rejected => file!("fugue", "cross-circle"),
            Self::Unknown => file!("fugue", "balloon-smiley-sad"),
            Self::Example => file!("fugue", "chalkboard-text"),
            Self::ByCaffeine => file!("fugue", "cup"),
            Self::BySolver => file!("fugue", "flask"),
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
            Self::Proved => "proof finished",
            Self::Unfinished => "proof unfinished",
            Self::Todo => "proof not started (todo)",
            Self::Postulate => "postulate",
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
    let read = |file| {
        Some(
            image::load_from_memory_with_format(file, ImageFormat::Png)
                .ok()?
                .into_rgba8(),
        )
    };
    let drawing = kind.drawing();
    let mut source = read(drawing.base)?;
    if drawing.inverted {
        for pixel in source.pixels_mut() {
            for colour in &mut pixel.0[..3] {
                *colour = 255 - *colour;
            }
        }
    }
    if let Some((over, (right, down))) = drawing.over {
        imageops::overlay(&mut source, &read(over)?, right, down);
    }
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
