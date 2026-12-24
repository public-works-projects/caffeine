//! Kind icons: small bitmaps bundled as their authors drew them, 16 pixels
//! square, and shown that size beside the text at every density of display.
//!
//! The renderer samples images smoothly, so an icon is never stretched by
//! it: the drawing is made here at the size it has in device pixels and
//! drawn at exactly that size on whole device pixels. Where the density is
//! a whole number every pixel is repeated that many times and nothing else
//! is done. In between it is resampled with the Lanczos window of three
//! lobes, which the owner chose by eye among eight ways of doing it.
//!
//! An icon stands in the first line of the text beside it, its middle at
//! the middle of that text's capital letters. Most of what follows an icon
//! begins with a name, a figure or a bracket, which are as tall as the
//! capitals or taller.
//!
//! `Kind::file` is the one place that says which drawing stands for what,
//! and `Kind::drawing` which kinds have a second drawing laid over theirs.
//! The two are put together here, pixel on pixel, and no file is changed.
//! The files and their licences are in `ui/assets/icons`.

use std::{cell::RefCell, collections::HashMap, panic::Location, sync::Arc};

use gpui_kit::{component::tooltip::Tooltip, prelude::*, *};
use image::{Frame, ImageFormat, RgbaImage, imageops};

/// The side of every icon, in the pixels it was drawn in.
const SIDE: u32 = 16;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    Premise,
    /// What a Steps proof supposes with `assume`.
    Supposition,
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
            Self::Supposition => file!("fugue", "flag-purple"),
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
            Self::Open => file!("fugue", "construction"),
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
            Self::Supposition => "supposition",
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
    /// Each drawing at each size in device pixels it has been asked for.
    static DRAWN: RefCell<HashMap<(Kind, u32), Arc<RenderImage>>> = RefCell::default();
}

/// How far the resampling looks to either side, in pixels of the drawing.
const LOBES: i32 = 3;

/// The Lanczos window: how much a pixel of the drawing `away` pixels from
/// a place counts there.
fn window(away: f32) -> f32 {
    let lobes = LOBES as f32;
    if away == 0. {
        return 1.;
    }
    if away.abs() >= lobes {
        return 0.;
    }
    let turn = std::f32::consts::PI * away;
    lobes * turn.sin() * (turn / lobes).sin() / (turn * turn)
}

/// The pixels of the drawing that count for the device pixel `at` of
/// `side` in a row, each with its weight; the weights add up to one. Some
/// of the pixels are off the edge of the drawing.
fn counted(at: u32, side: u32) -> impl Iterator<Item = (i32, f32)> {
    let middle = (at as f32 + 0.5) * SIDE as f32 / side as f32 - 0.5;
    let first = middle.floor() as i32 - LOBES + 1;
    let weight = move |pixel: i32| window(middle - pixel as f32);
    let sum: f32 = (first..first + 2 * LOBES).map(weight).sum();
    (first..first + 2 * LOBES).map(move |pixel| (pixel, weight(pixel) / sum))
}

/// The drawing resampled to `side` device pixels square.
///
/// Colours are weighed by how solid their pixel is, so nothing leaks out
/// of what is see-through, and what is off the edge is see-through. They
/// are mixed as the numbers of the file, not as amounts of light. The
/// window overshoots beside a hard edge; a result is held to what a pixel
/// can be, no colour more than solid, so that no fringe shows on the pane.
fn stretched(source: &RgbaImage, side: u32) -> RgbaImage {
    let solid = |x: i32, y: i32| -> [f32; 4] {
        let inside = |at: i32| (0..SIDE as i32).contains(&at);
        if !inside(x) || !inside(y) {
            return [0.; 4];
        }
        let [red, green, blue, alpha] = source.get_pixel(x as u32, y as u32).0;
        let alpha = alpha as f32 / 255.;
        [
            red as f32 * alpha,
            green as f32 * alpha,
            blue as f32 * alpha,
            alpha * 255.,
        ]
    };
    let add = |sum: &mut [f32; 4], pixel: [f32; 4], weight: f32| {
        for (sum, part) in sum.iter_mut().zip(pixel) {
            *sum += part * weight;
        }
    };
    // Across first, each row of the drawing by itself, then down.
    let across = |x: u32, row: i32| {
        let mut sum = [0.; 4];
        for (column, weight) in counted(x, side) {
            add(&mut sum, solid(column, row), weight);
        }
        sum
    };
    RgbaImage::from_fn(side, side, |x, y| {
        let mut sum = [0.; 4];
        for (row, weight) in counted(y, side) {
            add(&mut sum, across(x, row), weight);
        }
        let alpha = sum[3].clamp(0., 255.);
        if alpha < 0.5 {
            return image::Rgba([0; 4]);
        }
        let colour = |sum: f32| (sum.clamp(0., alpha) * 255. / alpha + 0.5) as u8;
        image::Rgba([
            colour(sum[0]),
            colour(sum[1]),
            colour(sum[2]),
            (alpha + 0.5) as u8,
        ])
    })
}

/// The drawing `side` device pixels square, in the byte order the renderer
/// takes. `None` if the file is not a picture.
fn drawn(kind: Kind, side: u32) -> Option<Arc<RenderImage>> {
    if let Some(image) = DRAWN.with_borrow(|drawn| drawn.get(&(kind, side)).cloned()) {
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
    let mut scaled = match side % SIDE {
        // A whole number of times: the pixels as they are, repeated.
        0 => RgbaImage::from_fn(side, side, |x, y| {
            *source.get_pixel(x * SIDE / side, y * SIDE / side)
        }),
        _ => stretched(&source, side),
    };
    for pixel in scaled.pixels_mut() {
        pixel.0.swap(0, 2);
    }
    let image = Arc::new(RenderImage::new(vec![Frame::new(scaled)]));
    DRAWN.with_borrow_mut(|drawn| drawn.insert((kind, side), image.clone()));
    Some(image)
}

/// The side of an icon in device pixels: 16 pixels beside the text, to the
/// nearest whole device pixel.
fn side(density: f32) -> u32 {
    (whole(SIDE as f32 * density) as u32).max(1)
}

/// The height of a line of the text around, as text itself is laid out: on
/// whole device pixels.
fn line(window: &Window) -> Pixels {
    window.pixel_snap(window.line_height())
}

/// The nearest whole number, halves upward, so that the same place is
/// rounded the same way in every row.
fn whole(value: f32) -> f32 {
    (value + 0.5).floor()
}

/// The drawing itself: as wide as it is drawn and as tall as a line of the
/// text around it, in which it is set by the letters of that text.
struct Bitmap(Kind);

impl Element for Bitmap {
    type RequestLayoutState = ();
    type PrepaintState = ();

    fn id(&self) -> Option<ElementId> {
        None
    }

    fn source_location(&self) -> Option<&'static Location<'static>> {
        None
    }

    fn request_layout(
        &mut self,
        _: Option<&GlobalElementId>,
        _: Option<&InspectorElementId>,
        window: &mut Window,
        cx: &mut App,
    ) -> (LayoutId, ()) {
        let (density, line) = (window.scale_factor(), line(window));
        let side = side(density) as f32 / density;
        let mut style = Style::default();
        style.size.width = px(side).into();
        style.size.height = line.into();
        style.flex_shrink = 0.;
        (window.request_layout(style, [], cx), ())
    }

    fn prepaint(
        &mut self,
        _: Option<&GlobalElementId>,
        _: Option<&InspectorElementId>,
        _: Bounds<Pixels>,
        _: &mut (),
        _: &mut Window,
        _: &mut App,
    ) {
    }

    fn paint(
        &mut self,
        _: Option<&GlobalElementId>,
        _: Option<&InspectorElementId>,
        bounds: Bounds<Pixels>,
        _: &mut (),
        _: &mut (),
        window: &mut Window,
        _: &mut App,
    ) {
        let (density, line) = (window.scale_factor(), line(window));
        let side = side(density);
        let Some(image) = drawn(self.0, side) else {
            return;
        };
        // Where the text of this line has the middle of its capitals.
        let text = window.text_style();
        let size = text.font_size.to_pixels(window.rem_size());
        let system = window.text_system();
        let font = system.resolve_font(&text.font());
        // The baseline is where a line of this text has it: the letters
        // stand in the middle of the line by the measure the line itself
        // is laid out with, and their baseline is put on a whole device
        // pixel, a half going up the screen.
        let letters = system.shape_line("H".into(), size, &[text.to_run(1)], None);
        let (ascent, descent) = (letters.ascent, letters.descent);
        let baseline = bounds.top() + (line - ascent - descent) / 2. + ascent;
        let baseline = (f32::from(baseline) * density - 0.5).ceil();
        let capital = f32::from(system.cap_height(font, size)) * density;
        let side = side as f32;
        let left = whole(f32::from(bounds.left()) * density);
        let top = whole(baseline - capital / 2. - side / 2.);
        let place = Bounds::new(
            point(px(left / density), px(top / density)),
            gpui_kit::size(px(side / density), px(side / density)),
        );
        (window.paint_image(place, place, Corners::default(), image, 0, false)).ok();
    }
}

/// The icon in the first line of the text it is put beside, with a tooltip
/// naming the kind, or `named` when the kind is one this file has no word
/// for. It is as tall as a line of that text, so a row may start its
/// children at the top or set them by their middles.
pub fn icon(id: impl Into<ElementId>, kind: Kind) -> Stateful<Div> {
    named(id, kind, kind.name())
}

pub fn named(id: impl Into<ElementId>, kind: Kind, name: impl Into<SharedString>) -> Stateful<Div> {
    let name: SharedString = name.into();
    div()
        .id(id)
        .flex_none()
        .child(Bitmap(kind))
        .tooltip(move |window, cx| Tooltip::new(name.clone()).build(window, cx))
}
