//! The open-goal block of the answer: which case is open and the ground
//! constraints the kernel retained for it.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use crate::reply::{Assignment, Diagnostic};

use super::muted;

/// Nothing for a diagnostic that is not an open goal.
pub fn open_goal(error: &Diagnostic, cx: &App) -> Vec<Div> {
    let Some(theorem) = &error.theorem else {
        return Vec::new();
    };
    let case = match &error.case {
        Some(case) => format!("theorem {theorem}, case {case}"),
        None => format!("theorem {theorem}"),
    };
    let mut rows = vec![div().child(case)];
    if let Some(assignment) = &error.assignment {
        rows.push(muted(caption(assignment), cx));
        rows.push(table(assignment, cx));
    }
    rows
}

/// These are the kernel's retained constraints, not a counterexample.
fn caption(assignment: &Assignment) -> String {
    let mut caption = "Retained ground constraints".to_owned();
    if assignment.partial_datatypes {
        caption.push_str(" · datatypes partial");
    }
    if assignment.truncated {
        caption.push_str(" · truncated");
    }
    caption
}

/// Two tight columns: the rendered term and its Boolean value.
fn table(assignment: &Assignment, cx: &App) -> Div {
    let theme = cx.theme();
    let rows = assignment.values.iter().map(|item| {
        let (value, color) = match item.value {
            true => ("true", theme.success),
            false => ("false", theme.danger),
        };
        div()
            .flex()
            .gap_3()
            .child(div().flex_1().min_w_0().child(item.term.clone()))
            .child(div().flex_none().text_color(color).child(value))
    });
    div()
        .flex()
        .flex_col()
        .font_family(theme.mono_font_family.clone())
        .text_xs()
        .children(rows)
}
