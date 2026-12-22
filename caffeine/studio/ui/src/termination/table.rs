//! One recursive group as it is shown: its members, each call with the
//! comparisons the reply gives for it, and the proposed lines.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use crate::{
    cases,
    focus::Focus,
    icons::{self, Kind},
    recursion::{Group, Row},
};

const NONE: &str = "No proposal: no certificate was found within this search.";
const CHECKED: &str = "Checked as it stands: no edit is offered.";

/// With a focus, its calls are marked and the groups it is no member of
/// are dimmed.
pub fn group(group: &Group, focus: Option<&Focus>, window: &Window, cx: &App) -> Div {
    let member = focus.map(|focus| group.members.contains(&focus.spec));
    let held = |row: &Row| {
        let held = focus.map(|focus| focus.holds(&row.caller, row.case.as_deref()));
        held.filter(|held| *held)
    };
    let theme = cx.theme();
    let error = group.error.as_ref().map(|error| {
        let text = format!(
            "line {}, column {}: {}",
            error.line, error.column, error.message
        );
        div().text_color(theme.danger).child(text)
    });
    let rows = match &group.rows {
        Some(rows) if rows.is_empty() => vec![dim("No call within the group.", cx)],
        Some(rows) => (rows.iter())
            .map(|row| cases::marked(call(group, row, window, cx), held(row), cx))
            .collect(),
        None => vec![dim("The call table is unavailable.", cx)],
    };
    let proposal = match &group.proposal {
        Some(lines) => div()
            .flex()
            .flex_col()
            .children(lines.iter().map(|(member, line)| {
                (div().flex().gap_x_2())
                    .child(
                        div()
                            .text_color(theme.muted_foreground)
                            .child(format!("proof {member}")),
                    )
                    .child(
                        div()
                            .font_family(theme.mono_font_family.clone())
                            .child(line.clone()),
                    )
            })),
        None if group.checked == Some(true) => dim(CHECKED, cx),
        None => dim(NONE, cx),
    };
    div()
        .flex()
        .flex_col()
        .when(member == Some(false), |group| group.opacity(0.55))
        .child(format!("Group · {}", group.members.join(", ")))
        .children(error)
        .child(div().flex().flex_col().pl_2().children(rows))
        .child(dim("Proposed measures", cx))
        .child(proposal.pl_2())
}

fn dim(text: &'static str, cx: &App) -> Div {
    div().text_color(cx.theme().muted_foreground).child(text)
}

/// A call: who calls whom and where, then for each argument of the callee
/// how it compares with each parameter of the caller.
fn call(group: &Group, row: &Row, window: &Window, cx: &App) -> Div {
    let theme = cx.theme();
    let mut place = match &row.case {
        Some(case) => format!("case {case} · line {}", row.line),
        None => format!("line {}", row.line),
    };
    if row.implicit {
        place.push_str(" · implicit");
    }
    let names = |member: &str| group.parameters.get(member).cloned().unwrap_or_default();
    let (ours, theirs) = (names(&row.caller), names(&row.callee));
    let name = |list: &[String], at: usize| match list.get(at) {
        Some(name) => name.clone(),
        None => format!("#{}", at + 1),
    };
    let arguments = row.relations.iter().enumerate().map(|(argument, cells)| {
        let cells = cells.iter().enumerate().map(|(parameter, relation)| {
            let color = match relation.as_str() {
                "smaller" => theme.success,
                "same" => theme.foreground,
                _ => theme.muted_foreground,
            };
            (div().w(px(96.)).flex_none().text_color(color))
                .child(format!("{} {relation}", name(&ours, parameter)))
        });
        (div().flex().font_family(theme.mono_font_family.clone()))
            .child(div().w(px(40.)).flex_none().child(name(&theirs, argument)))
            .children(cells)
    });
    div()
        .flex()
        .flex_col()
        .child(
            (div().flex().flex_wrap().gap_x_2())
                .child(icons::icon("kind", Kind::Decrease, window))
                .child(format!("{} → {}", row.caller, row.callee))
                .child(div().text_color(theme.muted_foreground).child(place)),
        )
        .child(div().flex().flex_col().pl_2().children(arguments))
}
