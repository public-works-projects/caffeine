//! The discovery block of the answer: what Z3 suggested for the open cases.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use crate::{
    document::Discovery,
    suggestion::{Case, Suggestion},
};

use super::muted;

pub fn discovery(state: &Discovery, cx: &App) -> Vec<Div> {
    let danger = cx.theme().danger;
    match state {
        Discovery::Idle => Vec::new(),
        Discovery::Pending => vec![muted("Asking Z3…", cx)],
        Discovery::Failed(message) => {
            vec![div().text_color(danger).child(format!("Z3: {message}"))]
        }
        Discovery::Answered(reply) => answered(reply, cx),
    }
}

fn answered(reply: &Suggestion, cx: &App) -> Vec<Div> {
    let theme = cx.theme();
    let mut rows = vec![div().font_weight(FontWeight::SEMIBOLD).child("Z3")];
    if let Some(error) = &reply.error {
        rows.push(div().text_color(theme.danger).child(error.clone()));
    }
    rows.extend(
        reply
            .cases
            .iter()
            .filter(|case| !case.checked)
            .map(|case| case_block(case, cx)),
    );
    if reply.solver_failed {
        let failed = "The solver failed and was discarded.";
        rows.push(div().text_color(theme.danger).child(failed));
    }
    rows.push(match reply.proposal {
        Some(_) => div()
            .text_color(theme.success)
            .child("Replay accepts these lines."),
        None => muted("No proposal: replay accepted no complete source.", cx),
    });
    rows
}

fn case_block(case: &Case, cx: &App) -> Div {
    let mono = cx.theme().mono_font_family.clone();
    let counts = format!(
        "observations {} · snapshots {}",
        case.observations.len(),
        case.snapshots.len()
    );
    let lines = case.lines.iter().map(|line| div().child(line.clone()));
    let notes = case.notes.iter().map(|note| div().child(note.clone()));
    let mut block = div()
        .flex()
        .flex_col()
        .gap_1()
        .child(format!("theorem {}, case {}", case.theorem, case.name));
    if !case.solver.is_empty() {
        block = block.child(muted(case.solver.clone(), cx));
    }
    if !case.dependencies.is_empty() {
        let after = format!(
            "After the lines suggested for {}",
            case.dependencies.join(", ")
        );
        block = block.child(muted(after, cx));
    }
    block
        .child(
            div()
                .flex()
                .flex_col()
                .font_family(mono)
                .text_xs()
                .children(lines),
        )
        .children(notes)
        .child(muted(counts, cx))
}
