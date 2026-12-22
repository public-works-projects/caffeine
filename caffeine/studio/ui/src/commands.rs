//! The area commands, their keys, and the geometry of moving focus.

use gpui_kit::{App, Bounds, KeyBinding, Pixels, actions};

actions!(
    studio,
    [
        SplitRight,
        SplitDown,
        CloseArea,
        ToggleMaximise,
        FocusLeft,
        FocusRight,
        FocusUp,
        FocusDown,
        NextEditorType,
        SwapWithNext,
        ResetLayout,
        LoadExample
    ]
);

/// Alt with a letter: unused by the kit's text editor and, on Linux and
/// Windows, by the browser.
pub fn bind_keys(cx: &mut App) {
    cx.bind_keys([
        KeyBinding::new("alt-v", SplitRight, None),
        KeyBinding::new("alt-s", SplitDown, None),
        KeyBinding::new("alt-x", CloseArea, None),
        KeyBinding::new("alt-m", ToggleMaximise, None),
        KeyBinding::new("alt-h", FocusLeft, None),
        KeyBinding::new("alt-l", FocusRight, None),
        KeyBinding::new("alt-k", FocusUp, None),
        KeyBinding::new("alt-j", FocusDown, None),
        KeyBinding::new("alt-t", NextEditorType, None),
        KeyBinding::new("alt-w", SwapWithNext, None),
        KeyBinding::new("alt-shift-r", ResetLayout, None),
        KeyBinding::new("alt-shift-e", LoadExample, None),
    ]);
}

#[derive(Clone, Copy, Debug)]
pub enum Direction {
    Left,
    Right,
    Up,
    Down,
}

/// The index of the area nearest to `from` in `direction`: it must lie beyond
/// that edge and share part of the edge's extent. The smallest gap wins, then
/// the closest centre.
pub fn neighbour(
    from: Bounds<Pixels>,
    others: &[Bounds<Pixels>],
    direction: Direction,
) -> Option<usize> {
    let slack = 2.;
    let edges = |b: &Bounds<Pixels>| {
        let (left, top) = (b.origin.x.as_f32(), b.origin.y.as_f32());
        (
            left,
            top,
            left + b.size.width.as_f32(),
            top + b.size.height.as_f32(),
        )
    };
    let (left, top, right, bottom) = edges(&from);
    let mut best: Option<(usize, (f32, f32))> = None;
    for (ix, other) in others.iter().enumerate() {
        let (l, t, r, b) = edges(other);
        let across = l.max(left) < r.min(right);
        let along = t.max(top) < b.min(bottom);
        let (gap, shares) = match direction {
            Direction::Left => (left - r, along),
            Direction::Right => (l - right, along),
            Direction::Up => (top - b, across),
            Direction::Down => (t - bottom, across),
        };
        if !shares || gap < -slack {
            continue;
        }
        let centre = match direction {
            Direction::Left | Direction::Right => ((t + b) - (top + bottom)).abs(),
            Direction::Up | Direction::Down => ((l + r) - (left + right)).abs(),
        };
        if best.is_none_or(|(_, score)| (gap, centre) < score) {
            best = Some((ix, (gap, centre)));
        }
    }
    best.map(|(ix, _)| ix)
}
