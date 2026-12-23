//! What is in scope at the cursor, as the facts editor lists it: the facts
//! in the order they came into scope, the goals still outstanding, and the
//! specs the search may use. A row that has a place in the text points it
//! out in the source editors under the pointer, and keeps pointing when
//! clicked.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use super::FactsEditor;
use crate::{
    focus::{Fact, Scope, Span, bare},
    icons::{self, Kind},
};

/// Said beside a goal a use has to wait for. The row points the use out.
const NEEDED: &str = "needed before this use";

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
            this.over.0 = over.then_some(span);
            let span = this.over.1.or(this.over.0);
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

    /// A use as the text has it. The name leads to the spec it names,
    /// when the text declares one of that name.
    fn origin(&self, at: usize, fact: &Fact, scope: &Scope, cx: &mut Context<Self>) -> Option<Div> {
        let written = fact.origin()?;
        let name = fact.use_name.clone()?;
        let rest = written[name.len()..].to_owned();
        let place = scope
            .declared(&name)
            .filter(|_| self.document.read(cx).scope_current());
        let place = place.map(|spec| (spec.line, spec.column));
        let link = cx.theme().link;
        let name = div().id(("origin", at)).child(name);
        let name = match place {
            Some((line, column)) => name
                .text_color(link)
                .cursor_pointer()
                .hover(|name| name.underline())
                .on_click(cx.listener(move |this, _, _, cx| {
                    cx.stop_propagation();
                    this.document
                        .update(cx, |document, cx| document.go_to(line, column, cx));
                })),
            None => name,
        };
        Some(div().flex().child(name).child(rest))
    }

    /// Beside a recursive use: a way to the statement check that licensed
    /// it, when the language names one.
    fn licence(&self, at: usize, fact: &Fact, cx: &mut Context<Self>) -> Option<Stateful<Div>> {
        let span = fact
            .licensed_by
            .filter(|_| self.document.read(cx).scope_current())?;
        let source = self.document.read(cx).source();
        let before = source.get(..span.start).unwrap_or_default();
        let line = before.matches('\n').count() + 1;
        let show = cx.listener(move |this, _, _, cx| {
            cx.stop_propagation();
            this.document
                .update(cx, |document, cx| document.pin(span, cx));
        });
        // Over the link the check is pointed out; off it, the use again.
        let over = cx.listener(move |this, over: &bool, _, cx| {
            this.over.1 = over.then_some(span);
            let span = this.over.1.or(this.over.0);
            this.document
                .update(cx, |document, cx| document.hover(span, cx));
        });
        Some(
            (div().id(("licence", at)).cursor_pointer())
                .text_color(cx.theme().link)
                .hover(|tag| tag.underline())
                .on_hover(over)
                .on_click(show)
                .child(format!("licensed by the check at line {line}")),
        )
    }

    pub(super) fn section(&self, heading: String, rows: Vec<Stateful<Div>>, cx: &App) -> Div {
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
    pub(super) fn lists(&self, scope: &Scope, cx: &mut Context<Self>) -> Vec<Div> {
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
            Kind::Unknown => icons::named("kind", kind, word.to_owned()),
            kind => icons::icon("kind", kind),
        };
        // What holds comes first, in the colour of the text; where it came
        // from follows it, stepped back, and gives way when the row is
        // too narrow for both.
        let body = |formula: Div, source: Div| {
            (div().flex().flex_1().min_w_0().gap_x_2())
                .child(formula.flex_shrink_0().max_w(relative(0.8)))
                .child(
                    (source.flex().gap_x_2().min_w_0())
                        .overflow_hidden()
                        .whitespace_nowrap()
                        .text_color(dim),
                )
        };
        let formula = |text: &str| div().font_family(mono.clone()).child(bare(text).to_owned());
        let facts = scope.facts.iter().enumerate().map(|(at, fact)| {
            let label = fact.label.clone().map(|label| div().child(label));
            let origin =
                (self.origin(at, fact, scope, cx)).map(|origin| origin.font_family(mono.clone()));
            let source = (div().children(label).children(origin))
                .children(self.licence(at, fact, cx))
                .children(
                    fact.local_to_goal
                        .then(|| div().text_color(warning).child(PRIVATE)),
                );
            // Dimmed and tagged: later steps may not use it.
            let text = formula(&fact.text).when(fact.local_to_goal, |text| text.text_color(dim));
            (self
                .row(("fact", at), fact.span, cx)
                .child(kind(Kind::of_fact(&fact.kind), &fact.kind)))
            .child(body(text, source))
        });
        let facts: Vec<_> = facts.collect();
        let variables = scope.bindings.iter().enumerate().map(|(at, binding)| {
            (self.row(("variable", at), binding.span, cx))
                .font_family(mono.clone())
                .child(format!("{}:", binding.name))
                .child(div().text_color(dim).child(binding.sort.clone()))
        });
        let variables: Vec<_> = variables.collect();
        let goals = scope.goals.iter().enumerate().map(|(at, goal)| {
            let which = goal.check_index.map(|index| format!("check {}", index + 1));
            let arm = goal.arm.as_ref().map(|arm| format!("arm {arm}"));
            // A goal with a place of its own is what the use there waits for.
            let needed = goal.span.map(|_| div().text_color(warning).child(NEEDED));
            let source = (div().children(which.map(|which| div().child(which))))
                .children(arm.map(|arm| div().child(arm)))
                .children(needed);
            (self
                .row(("goal", at), goal.span, cx)
                .child(kind(Kind::of_goal(&goal.kind), &goal.kind)))
            .child(body(formula(&goal.text), source))
        });
        let goals: Vec<_> = goals.collect();
        let allows = scope.allows.iter().enumerate().map(|(at, allow)| {
            let name = div().font_family(mono.clone()).child(allow.name.clone());
            (self.row(("allow", at), Some(allow.span), cx))
                .child(icons::icon("kind", Kind::Allowed))
                .child(name)
        });
        let allows: Vec<_> = allows.collect();
        vec![
            self.section(
                format!("Variables here ({})", variables.len()),
                variables,
                cx,
            ),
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
