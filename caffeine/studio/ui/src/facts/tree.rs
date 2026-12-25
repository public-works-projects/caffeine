//! The facts while Steps holds a proof as a tree of suppositions: one
//! tree in place of the two lists. What rests on nothing comes first;
//! each supposition is a row, with the facts and goals that rest on it
//! set in beneath it. The rows are the lists' own.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use super::FactsEditor;
use crate::{
    icons::{self, Kind},
    steps::{Row, Tree},
};

/// How far each supposition sets its rows in.
const STEP_IN: Pixels = px(16.);

impl FactsEditor {
    /// The tree as one section. Its heading counts the facts drawn and
    /// the goals still to be met.
    pub(super) fn tree(&self, tree: &Tree, current: bool, cx: &mut Context<Self>) -> Div {
        let (mono, dim) = {
            let theme = cx.theme();
            (theme.mono_font_family.clone(), theme.muted_foreground)
        };
        // The text the tree was read for: its places are places in that
        // one, also while a newer text waits to be read.
        let (source, cursor) = {
            let document = self.document.read(cx);
            let read = document.stepped().map(|stepped| stepped.source.clone());
            (read.unwrap_or_default(), document.cursor())
        };
        let rows = tree.detailed(&source);
        // The arm the cursor is in, when the tree is of the text as it is.
        let within = tree.arm_at(cursor).filter(|_| current);
        let primary = cx.theme().primary;
        let count = |wanted: fn(&Row) -> bool| rows.iter().filter(|row| wanted(&row.0)).count();
        let facts = count(|row| matches!(row, Row::Fact(..)));
        let unmet = count(|row| matches!(row, Row::Goal(_, _, false, _)));
        // A row is its kind's icon and its formula, and leads to its place
        // in the text. Where a fact came from is said by its icon when
        // asked, and pointed out in the text while the pointer is on it.
        let drawn = rows.iter().enumerate().map(|(at, (row, detail))| {
            let gray = detail.as_ref().is_some_and(|detail| detail.gray);
            let (depth, formula, span, kind, named) = match *row {
                Row::Supposition(depth, formula, span) if gray => {
                    let from_iff = detail.as_ref().is_some_and(|detail| detail.from_iff);
                    let idle = match from_iff {
                        true => "This iff adds nothing here",
                        false => "Nothing has been learned here yet",
                    };
                    (depth, formula, span, Kind::Idle, idle)
                }
                Row::Supposition(depth, formula, span) => {
                    (depth, formula, span, Kind::Supposition, "supposition")
                }
                Row::Fact(depth, formula, span) if gray => {
                    (depth, formula, Some(span), Kind::Trivial, "fact")
                }
                Row::Fact(depth, formula, span) => {
                    (depth, formula, Some(span), Kind::Checked, "fact")
                }
                Row::Goal(depth, formula, true, span) => {
                    (depth, formula, span, Kind::Checked, "goal, met")
                }
                Row::Goal(depth, formula, false, span) => {
                    (depth, formula, span, Kind::Goal, "goal")
                }
            };
            // A met goal and a fact that is always true are drawn dimly.
            let met =
                matches!(row, Row::Goal(_, _, true, _)) || (gray && matches!(row, Row::Fact(..)));
            let lifts = format!("Held here by the braces. `unrestrict {formula}` lifts it out.");
            let formula = div().font_family(mono.clone()).child(formula.to_owned());
            let said = match detail {
                Some(detail) if !detail.how.is_empty() => format!("{named}, {}", detail.how),
                _ => named.to_owned(),
            };
            // A fact its arm holds in has a small lock after it that says
            // how it is let out.
            let held = detail
                .as_ref()
                .filter(|detail| detail.held)
                .map(|_| icons::named(("held", at), Kind::Held, lifts.clone()));
            // The arm the cursor is in is tinted as the text it marks is.
            let here = within.is_some() && detail.as_ref().and_then(|detail| detail.arm) == within;
            let from = detail.as_ref().map(|detail| detail.from.clone());
            // A remark is a small icon after the formula that says it when
            // asked and leads to what it is about.
            let remarks = detail.iter().flat_map(|detail| detail.remarks.iter());
            let remarks = remarks.enumerate().map(|(nth, remark)| {
                let kind = match remark.warning {
                    true => Kind::Open,
                    false => Kind::Remark,
                };
                let icon = icons::named(("remark", at * 8 + nth), kind, remark.message.to_owned());
                let Some(first) = remark.about.first().copied().filter(|_| current) else {
                    return icon;
                };
                icon.on_click(cx.listener(move |this, _, _, cx| {
                    cx.stop_propagation();
                    this.document
                        .update(cx, |document, cx| document.go_to_offset(first.start, cx));
                }))
            });
            let remarks: Vec<_> = remarks.collect();
            let span = span.filter(|_| current);
            // An arm leads to just inside its opening brace, where the
            // tree still has its row; any other row to where it begins.
            let arm = detail.as_ref().and_then(|detail| detail.arm);
            let to = arm.map(|arm| arm.start + 1).or(span.map(|span| span.start));
            (self.leading_to(
                ("tree", at),
                span,
                to.unwrap_or_default(),
                from.unwrap_or_default(),
                cx,
            ))
            .child(icons::named("kind", kind, said))
            .child(formula.when(met, |formula| formula.text_color(dim)))
            .children(held)
            .children(remarks)
            .pl(STEP_IN * depth as f32)
            .when(here, |row| row.bg(primary.opacity(0.16)))
        });
        let drawn: Vec<_> = drawn.collect();
        // The tree is the proof as far as the cursor, not the whole of it:
        // a proof Steps has checked still has its goal outstanding before
        // its `close`.
        let heading =
            format!("Facts and goals at the cursor ({facts} facts · {unmet} goals outstanding)");
        self.section(heading, drawn, cx)
    }
}
