//! What is in scope at the cursor, as the facts editor lists it: the facts
//! in the order they came into scope, the goals still outstanding, and the
//! specs the search may use. A row that has a place in the text points it
//! out in the source editors under the pointer, and keeps pointing when
//! clicked.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use super::FactsEditor;
use crate::{
    focus::{Scope, Span},
    icons::{self, Kind},
};

/// Said beside a fact that is working towards the goal only.
const PRIVATE: &str = "private working";

impl FactsEditor {
    /// A row; with a place in the text it answers the pointer.
    fn row(
        &self,
        id: (&'static str, usize),
        span: Option<Span>,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let row = div().id(id).flex().flex_wrap().gap_x_2();
        let Some(span) = span.filter(|_| self.document.read(cx).scope_current()) else {
            return row;
        };
        let pointed = self.document.read(cx).pointed() == Some(span);
        let over = cx.listener(move |this, over: &bool, _, cx| {
            let span = over.then_some(span);
            this.document
                .update(cx, |document, cx| document.hover(span, cx));
        });
        let keep = cx.listener(move |this, _, _, cx| {
            this.document
                .update(cx, |document, cx| document.pin(span, cx));
        });
        let theme = cx.theme();
        row.cursor_pointer()
            .hover(|row| row.bg(theme.secondary))
            .when(pointed, |row| row.bg(theme.secondary))
            .on_hover(over)
            .on_click(keep)
    }

    fn section(&self, heading: String, rows: Vec<Stateful<Div>>, cx: &App) -> Div {
        let theme = cx.theme();
        div()
            .flex()
            .flex_col()
            .px_2()
            .py_1()
            .border_b_1()
            .border_color(theme.border)
            .child(div().text_color(theme.muted_foreground).child(heading))
            .children(rows)
    }

    /// The three lists of one scope.
    pub(super) fn lists(&self, scope: &Scope, window: &Window, cx: &mut Context<Self>) -> Vec<Div> {
        let (mono, dim, warning) = {
            let theme = cx.theme();
            (
                theme.mono_font_family.clone(),
                theme.muted_foreground,
                theme.warning,
            )
        };
        // A kind without a drawing of its own is named as the language names it.
        let kind = |kind: Kind, word: &str| match kind {
            Kind::Unknown => icons::named("kind", kind, word.to_owned(), window),
            kind => icons::icon("kind", kind, window),
        };
        let facts = scope.facts.iter().enumerate().map(|(at, fact)| {
            let label = fact.label.clone().map(|label| div().child(label));
            let text = div().font_family(mono.clone()).child(fact.text.clone());
            (self
                .row(("fact", at), fact.span, cx)
                .child(kind(Kind::of_fact(&fact.kind), &fact.kind)))
            .children(label)
            // Dimmed and tagged: later steps may not use it.
            .child(text.when(fact.local_to_goal, |text| text.text_color(dim)))
            .children(
                fact.local_to_goal
                    .then(|| div().text_color(warning).child(PRIVATE)),
            )
        });
        let facts: Vec<_> = facts.collect();
        let goals = scope.goals.iter().enumerate().map(|(at, goal)| {
            let which = goal.check_index.map(|index| format!("check {}", index + 1));
            (self
                .row(("goal", at), None, cx)
                .child(kind(Kind::of_goal(&goal.kind), &goal.kind)))
            .children(which.map(|which| div().child(which)))
            .child(div().font_family(mono.clone()).child(goal.text.clone()))
        });
        let goals: Vec<_> = goals.collect();
        let allows = scope.allows.iter().enumerate().map(|(at, allow)| {
            let name = div().font_family(mono.clone()).child(allow.name.clone());
            (self.row(("allow", at), Some(allow.span), cx))
                .child(icons::icon("kind", Kind::Allowed, window))
                .child(name)
        });
        let allows: Vec<_> = allows.collect();
        vec![
            self.section(format!("Facts in scope ({})", facts.len()), facts, cx),
            self.section(format!("Outstanding goals ({})", goals.len()), goals, cx),
            self.section(
                format!("Allowed specs in force ({})", allows.len()),
                allows,
                cx,
            ),
        ]
    }
}
