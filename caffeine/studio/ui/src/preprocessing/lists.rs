//! The lists under a stage's text: the run's preprocessing events, what
//! changed at the stage, and the run's search events. They scroll as one,
//! under a line of headings that stays in view.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use crate::suggestion::{Case, Snapshot};

/// The bridge's tags for what Z3 does before it searches.
const PREPROCESSING: [&str; 2] = ["der", "skolem"];
/// The bridge's tag for a trace that was cut short.
const TRUNCATED: &str = "truncated";

/// A list longer than this is drawn as its head and its tail, with the
/// number left out between them. The tail keeps a truncation marker in view.
const DRAWN: (usize, usize) = (300, 20);

/// One observation with the bridge's tag for it. The tag is shown, so an
/// unfamiliar or missing one is seen rather than dropped.
struct Event<'a> {
    kind: &'a str,
    text: &'a str,
}

fn events(case: &Case) -> Vec<Event<'_>> {
    let tagged = case.observations.iter().enumerate();
    tagged
        .map(|(index, text)| Event {
            kind: match case.event_kinds.get(index) {
                Some(Some(kind)) => kind,
                Some(None) => "unreadable",
                None => "untagged",
            },
            text,
        })
        .collect()
}

fn event_row(event: &Event<'_>, cx: &App) -> Div {
    let theme = cx.theme();
    let kind = div()
        .flex_none()
        .w(px(72.))
        .font_family(theme.mono_font_family.clone())
        .text_color(theme.muted_foreground)
        .child(event.kind.to_owned());
    div()
        .flex()
        .gap_2()
        .when(event.kind == TRUNCATED, |row| row.text_color(theme.warning))
        .child(kind)
        .child(div().flex_1().min_w_0().child(event.text.to_owned()))
}

/// The rows for `events`, leaving out the middle of a very long list.
fn drawn(events: &[Event<'_>], cx: &App) -> Vec<Div> {
    let (head, tail) = DRAWN;
    if events.len() <= head + tail {
        return events.iter().map(|event| event_row(event, cx)).collect();
    }
    let omitted = format!("… {} rows not drawn …", events.len() - head - tail);
    let gap = div().text_color(cx.theme().warning).child(omitted);
    let first = events[..head].iter().map(|event| event_row(event, cx));
    let last = events[events.len() - tail..]
        .iter()
        .map(|event| event_row(event, cx));
    first.chain([gap]).chain(last).collect()
}

fn section(heading: &str, rows: Vec<Div>, cx: &App) -> Div {
    let heading = div()
        .text_color(cx.theme().muted_foreground)
        .child(heading.to_owned());
    div().flex().flex_col().child(heading).children(rows)
}

pub fn lists(case: &Case, stage: &Snapshot, cx: &App) -> Div {
    let theme = cx.theme();
    let (before, during): (Vec<_>, Vec<_>) =
        (events(case).into_iter()).partition(|event| PREPROCESSING.contains(&event.kind));
    let rows = |events: &[Event<'_>]| drawn(events, cx);
    let changes = stage
        .changes
        .iter()
        .map(|change| div().child(change.clone()))
        .collect();
    let headings = [
        format!("Preprocessing events ({})", before.len()),
        format!("Changes at {} ({})", stage.name, stage.changes.len()),
        format!("Search events ({})", during.len()),
    ];
    let scrolled = div()
        .id("lists")
        .max_h(px(260.))
        .overflow_y_scroll()
        .flex()
        .flex_col()
        .gap_1()
        .px_2()
        .pb_1()
        .child(section(&headings[0], rows(&before), cx))
        .child(section(&headings[1], changes, cx))
        .child(section(&headings[2], rows(&during), cx));
    div()
        .flex_none()
        .flex()
        .flex_col()
        .text_xs()
        .border_t_1()
        .border_color(theme.border)
        .child(
            div()
                .px_2()
                .py_1()
                .text_color(theme.muted_foreground)
                .child(headings.join(" · ")),
        )
        .child(scrolled)
}
