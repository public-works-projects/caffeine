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

use crate::{
    evidence::{self, Evidence},
    suggestion::{Case, Snapshot, TypedEvent},
};

/// The bridge's tags for what Z3 does before it searches.
const PREPROCESSING: [&str; 2] = ["der", "skolem"];
/// The bridge's tag for a trace that was cut short.
const TRUNCATED: &str = "truncated";
/// Said on the event the proposed arithmetic line was made from.
const PROPOSED: &str = "The proposed arith line was made from this event.";
/// Where an event's sentence starts: under it go the rows about it.
const DETAIL: Pixels = px(132.);
/// The height of the region.
const HEIGHT: Pixels = px(240.);

#[derive(Clone, PartialEq)]
pub enum Row {
    Heading(String),
    Change(String),
    /// An observation, its one-based place among all the run's events, and
    /// the bridge's tag for it. The tag is shown, so an unfamiliar or
    /// missing one is seen, not dropped.
    Event {
        place: usize,
        kind: String,
        text: String,
        /// The proposed arithmetic line was made from this event.
        proposed: bool,
    },
    /// What an event's typed evidence adds to its sentence.
    Detail(String),
    /// Under the event the proposed arithmetic line was made from.
    Proposed,
}

/// The line of headings and every row under them, in order.
pub fn rows(case: &Case, stage: &Snapshot) -> (String, Vec<Row>) {
    let tagged = case.observations.iter().enumerate().map(|(index, text)| {
        let kind = match case.event_kinds.get(index) {
            Some(Some(kind)) => kind.as_str(),
            Some(None) => "unreadable",
            None => "untagged",
        };
        (index, kind, text)
    });
    let (before, during): (Vec<_>, Vec<_>) =
        tagged.partition(|(_, kind, _)| PREPROCESSING.contains(kind));
    let headings = [
        format!("Preprocessing events ({})", before.len()),
        format!("Changes at {} ({})", stage.name, stage.changes.len()),
        format!("Search events ({})", during.len()),
    ];
    let mut rows = vec![Row::Heading(headings[0].clone())];
    rows.extend(events(case, &before));
    rows.push(Row::Heading(headings[1].clone()));
    rows.extend(stage.changes.iter().cloned().map(Row::Change));
    rows.push(Row::Heading(headings[2].clone()));
    rows.extend(events(case, &during));
    (headings.join(" · "), rows)
}

fn events(case: &Case, list: &[(usize, &str, &String)]) -> Vec<Row> {
    let proposed = case
        .arithmetic_origin
        .as_ref()
        .and_then(|origin| origin.event);
    let mut rows = Vec::new();
    for (index, kind, text) in list {
        rows.push(Row::Event {
            place: index + 1,
            kind: (*kind).to_owned(),
            text: (*text).clone(),
            proposed: proposed == Some(*index),
        });
        if proposed == Some(*index) {
            rows.push(Row::Proposed);
        }
        let typed = case
            .typed_events
            .iter()
            .filter(|event| event.index == *index);
        rows.extend(
            typed
                .flat_map(|event| details(case, event))
                .map(Row::Detail),
        );
    }
    rows
}

/// What the reply ties an arithmetic event to: each row with the reason
/// the query has the assertion it is tied to, then how many rows are tied
/// to none. The terms are left to the event's own sentence: no origin is
/// claimed for a row the reply gives none for.
fn details(case: &Case, event: &TypedEvent) -> Vec<String> {
    let read = Some(&event.data)
        .filter(|_| event.kind == "arithmetic")
        .and_then(evidence::read);
    let Some(read) = read else {
        return Vec::new();
    };
    let reason = |assertion: usize| match case.origins.get(assertion) {
        Some(reason) => reason.clone(),
        None => format!("assertion {}", assertion + 1),
    };
    if let Evidence::Rewrite { assertion, .. } = &read {
        let rewritten = assertion.map(|assertion| format!("rewrites {}", reason(assertion)));
        return rewritten.into_iter().collect();
    }
    let rows = read.rows();
    let tied = rows.iter().filter_map(|row| {
        let reason = reason(row.assertion?);
        // A normalized binding is a match the reply found afterwards, not a
        // record of which assertion Z3 used.
        let tie = match row.binding.as_deref() {
            Some("normalized") => format!("matches {reason}, once both are normalized"),
            Some("equality_side") => format!("matches one side of the equality {reason}"),
            Some(other) => format!("matches {reason} ({other})"),
            None => reason,
        };
        Some(match &row.coefficient {
            Some(number) => format!("{number} × {tie}"),
            None => tie,
        })
    });
    let mut said: Vec<String> = tied.collect();
    let loose = rows.len() - said.len();
    if loose > 0 {
        said.push(format!(
            "{loose} of {} rows: the reply ties them to no assertion of the query",
            rows.len()
        ));
    }
    said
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
        Row::Detail(detail) => line.pl(DETAIL).child(detail.clone()),
        Row::Proposed => line.pl(DETAIL).text_color(theme.success).child(PROPOSED),
        Row::Event {
            place,
            kind,
            text,
            proposed,
        } => line
            .w_full()
            .flex()
            .gap_2()
            .when(kind == TRUNCATED, |line| line.text_color(theme.warning))
            .when(*proposed, |line| line.bg(theme.selection))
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
    let headings = (div().flex_none().px_2().py_1().text_xs())
        .text_color(theme.muted_foreground)
        .child(headings.to_owned());
    div()
        .min_h_0()
        .overflow_hidden()
        .flex()
        .flex_col()
        .border_t_1()
        .border_color(theme.border)
        .child(headings)
        .child(
            (div().relative().h(HEIGHT).min_h_0().w_full())
                .child(drawn.size_full())
                .vertical_scrollbar(state),
        )
}
