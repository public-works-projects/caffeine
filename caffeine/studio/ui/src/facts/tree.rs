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
        let unmet = count(|row| matches!(row, Row::Goal(_, goal) if !goal.met));
        let drawn = rows.iter().enumerate().map(|(at, row)| {
            let (depth, drawn) = match row {
                Row::Supposition(depth, formula, span) => {
                    let row = div().id(("supposition", at)).flex().flex_wrap().gap_x_2();
                    let formula = div().font_family(mono.clone()).child((*formula).to_owned());
                    let drawn = (self.leading(row, span.filter(|_| current), cx))
                        .child(icons::named("kind", Kind::Premise, "supposed".to_owned()))
                        .child(formula)
                        .child(div().text_color(dim).child("supposed"));
                    (*depth, drawn)
                }
                Row::Fact(depth, fact, from) => {
                    let from = from.map(|from| format!("from {from}"));
                    (
                        *depth,
                        self.fact_row(fact.id, (&fact.fact, None), from, current, cx),
                    )
                }
                Row::Goal(depth, goal) => (*depth, self.goal_row(at, goal, None, current, cx)),
            };
            drawn.pl(STEP_IN * depth as f32)
        });
        let drawn: Vec<_> = drawn.collect();
        let heading = format!("Facts and goals ({facts} facts · {unmet} goals outstanding)");
        self.section(heading, drawn, cx)
    }
}
