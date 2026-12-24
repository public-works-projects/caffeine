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
        let rows = tree.rows();
        let count = |wanted: fn(&Row) -> bool| rows.iter().filter(|row| wanted(row)).count();
        let facts = count(|row| matches!(row, Row::Fact(..)));
        let unmet = count(|row| matches!(row, Row::Goal(_, _, false, _)));
        // A row is its kind's icon and its formula, and leads to its place
        // in the text. Where it came from is not said here.
        let drawn = rows.iter().enumerate().map(|(at, row)| {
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
            let row = div().id(("tree", at)).flex().flex_wrap().gap_x_2();
            (self.leading(row, span.filter(|_| current), cx))
                .child(icons::named("kind", kind, named.to_owned()))
                .child(formula.when(met, |formula| formula.text_color(dim)))
                .pl(STEP_IN * depth as f32)
        });
        let drawn: Vec<_> = drawn.collect();
        let heading = format!("Facts and goals ({facts} facts · {unmet} goals outstanding)");
        self.section(heading, drawn, cx)
    }
}
