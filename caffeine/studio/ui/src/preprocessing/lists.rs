//! The lists under a stage's text: the run's preprocessing events, what
//! changed at the stage, and the run's search events. They are one
//! virtualised list, so every row is reachable however long the trace is,
//! under a line of headings that stays in view.

use std::rc::Rc;

use gpui_kit::{
    component::{ActiveTheme, scroll::ScrollableElement},
    prelude::*,
    *,
};

use crate::suggestion::{Case, Snapshot};

/// The bridge's tags for what Z3 does before it searches.
const PREPROCESSING: [&str; 2] = ["der", "skolem"];
/// The bridge's tag for a trace that was cut short.
const TRUNCATED: &str = "truncated";
/// The height of the region.
const HEIGHT: Pixels = px(240.);

#[derive(Clone, PartialEq)]
pub enum Row {
    Heading(String),
    Change(String),
    /// An observation, its place in its list, and the bridge's tag for it.
    /// The tag is shown, so an unfamiliar or missing one is seen, not dropped.
    Event {
        place: usize,
        kind: String,
        text: String,
    },
}

/// The line of headings and every row under them, in order.
pub fn rows(case: &Case, stage: &Snapshot) -> (String, Vec<Row>) {
    let tagged = case.observations.iter().enumerate().map(|(index, text)| {
        let kind = match case.event_kinds.get(index) {
            Some(Some(kind)) => kind,
            Some(None) => "unreadable",
            None => "untagged",
        };
        (kind, text)
    });
    let (before, during): (Vec<_>, Vec<_>) =
        tagged.partition(|(kind, _)| PREPROCESSING.contains(kind));
    let headings = [
        format!("Preprocessing events ({})", before.len()),
        format!("Changes at {} ({})", stage.name, stage.changes.len()),
        format!("Search events ({})", during.len()),
    ];
    let mut rows = vec![Row::Heading(headings[0].clone())];
    rows.extend(events(&before));
    rows.push(Row::Heading(headings[1].clone()));
    rows.extend(stage.changes.iter().cloned().map(Row::Change));
    rows.push(Row::Heading(headings[2].clone()));
    rows.extend(events(&during));
    (headings.join(" · "), rows)
}

fn events(list: &[(&str, &String)]) -> Vec<Row> {
    let placed = list.iter().enumerate();
    let event = |(index, (kind, text)): (usize, &(&str, &String))| Row::Event {
        place: index + 1,
        kind: (*kind).to_owned(),
        text: (*text).clone(),
    };
    placed.map(event).collect()
}

/// A list state for `count` rows, scrolled to the top. Every row is
/// measured once, so the scrollbar spans the whole list from the start.
pub fn state(count: usize) -> ListState {
    ListState::new(count, ListAlignment::Top, HEIGHT).measure_all()
}

fn row(row: &Row, cx: &App) -> AnyElement {
    let theme = cx.theme();
    let dim = |text: String| {
        div()
            .flex_none()
            .font_family(theme.mono_font_family.clone())
            .text_color(theme.muted_foreground)
            .child(text)
    };
    let line = div().px_2().text_xs();
    match row {
        Row::Heading(heading) => line
            .pt_1()
            .text_color(theme.muted_foreground)
            .child(heading.clone()),
        Row::Change(change) => line.child(change.clone()),
        Row::Event { place, kind, text } => line
            .flex()
            .gap_2()
            .when(kind == TRUNCATED, |line| line.text_color(theme.warning))
            .child(dim(place.to_string()).w(px(36.)).text_right())
            .child(dim(kind.clone()).w(px(72.)))
            .child(div().flex_1().min_w_0().child(text.clone())),
    }
    .into_any_element()
}

/// The headings line over the list of `rows`, which `state` scrolls.
pub fn region(headings: &str, state: &ListState, rows: &Rc<Vec<Row>>, cx: &App) -> Div {
    let theme = cx.theme();
    let rows = rows.clone();
    let drawn = list(state.clone(), move |index, _, cx| match rows.get(index) {
        Some(found) => row(found, cx),
        None => div().into_any_element(),
    });
    let headings = (div().px_2().py_1().text_xs())
        .text_color(theme.muted_foreground)
        .child(headings.to_owned());
    div()
        .flex_none()
        .flex()
        .flex_col()
        .border_t_1()
        .border_color(theme.border)
        .child(headings)
        .child(
            (div().relative().h(HEIGHT).w_full())
                .child(drawn.size_full())
                .vertical_scrollbar(state),
        )
}
