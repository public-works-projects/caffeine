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
        let source = self.document.read(cx).source().clone();
        let rows = tree.detailed(&source);
        let count = |wanted: fn(&Row) -> bool| rows.iter().filter(|row| wanted(&row.0)).count();
        let facts = count(|row| matches!(row, Row::Fact(..)));
        let unmet = count(|row| matches!(row, Row::Goal(_, _, false, _)));
        // A row is its kind's icon and its formula, and leads to its place
        // in the text. Where a fact came from is said by its icon when
        // asked, and pointed out in the text while the pointer is on it.
        let drawn = rows.iter().enumerate().map(|(at, (row, detail))| {
            let (depth, formula, span, kind, named) = match *row {
                Row::Supposition(depth, formula, span) => {
                    (depth, formula, span, Kind::Supposition, "supposition")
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
            let met = matches!(row, Row::Goal(_, _, true, _));
            let formula = div().font_family(mono.clone()).child(formula.to_owned());
            let said = match detail {
                Some(detail) => format!("{named}, {}", detail.how),
                None => named.to_owned(),
            };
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
            let row = div().id(("tree", at)).flex().flex_wrap().gap_x_2();
            let span = span.filter(|_| current);
            (self.leading_with(row, span, from.unwrap_or_default(), cx))
                .child(icons::named("kind", kind, said))
                .child(formula.when(met, |formula| formula.text_color(dim)))
                .children(remarks)
                .pl(STEP_IN * depth as f32)
        });
        let drawn: Vec<_> = drawn.collect();
        let heading = format!("Facts and goals ({facts} facts · {unmet} goals outstanding)");
        self.section(heading, drawn, cx)
    }
}
