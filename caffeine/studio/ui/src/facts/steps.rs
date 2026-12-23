//! The facts while Steps is the checker: the state coming into the cursor
//! as Steps reports it. What holds comes first and where it came from
//! after it; a fact points out its own line and, more faintly, what it
//! was got from.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use super::FactsEditor;
use crate::{
    answer,
    cases::{self, Notes, Tone},
    focus::Span,
    icons::{self, Kind},
    steps::{Fact, Scope},
};

impl FactsEditor {
    /// A fact's row. While it is a place in the text as it stands, it
    /// answers the pointer.
    fn step(&self, at: usize, fact: &Fact, current: bool, cx: &mut Context<Self>) -> Stateful<Div> {
        let row = div().id(("step", at)).flex().flex_wrap().gap_x_2();
        if !current {
            return row;
        }
        let (span, with) = (fact.span, fact.inputs.clone());
        let pointed = self.document.read(cx).pointed() == Some(span);
        let from = with.clone();
        let over = cx.listener(move |this, over: &bool, _, cx| {
            this.over.0 = over.then_some(span);
            let (span, with) = (this.over.0, if *over { &from[..] } else { &[] });
            this.document
                .update(cx, |document, cx| document.hover_with(span, with, cx));
        });
        let keep = cx.listener(move |this, _, _, cx| {
            this.document
                .update(cx, |document, cx| document.pin_with(span, &with, cx));
        });
        let theme = cx.theme();
        row.cursor_pointer()
            .hover(|row| row.bg(theme.secondary))
            .when(pointed, |row| row.bg(theme.secondary))
            .on_hover(over)
            .on_click(keep)
    }

    /// Where a fact came from, as the line has it. An application leads to
    /// the statement of its rule, which is the second of its inputs.
    fn reason(
        &self,
        at: usize,
        fact: &Fact,
        current: bool,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let reason = div().id(("reason", at));
        if fact.assumed() {
            return reason.child(fact.reason.clone());
        }
        let rule: Option<Span> = fact.inputs.get(1).copied().filter(|_| current);
        let link = cx.theme().link;
        let name = div().id(("rule", at)).child(fact.reason.clone());
        let name = match rule {
            Some(rule) => name
                .text_color(link)
                .cursor_pointer()
                .hover(|name| name.underline())
                .on_click(cx.listener(move |this, _, _, cx| {
                    cx.stop_propagation();
                    this.document
                        .update(cx, |document, cx| document.go_to_offset(rule.start, cx));
                })),
            None => name,
        };
        reason.flex().gap_x_1().child("by").child(name)
    }

    fn step_lists(&self, scope: &Scope, current: bool, cx: &mut Context<Self>) -> Vec<Div> {
        let (mono, dim) = {
            let theme = cx.theme();
            (theme.mono_font_family.clone(), theme.muted_foreground)
        };
        let formula = |text: &str| div().font_family(mono.clone()).child(text.to_owned());
        let variables = scope.parameters.iter().enumerate().map(|(at, parameter)| {
            (div().id(("variable", at)).flex().flex_wrap().gap_x_2())
                .font_family(mono.clone())
                .child(format!("{}:", parameter.name))
                .child(div().text_color(dim).child(parameter.sort.clone()))
        });
        let variables: Vec<_> = variables.collect();
        let facts = scope.facts.iter().enumerate().map(|(at, fact)| {
            let icon = match fact.assumed() {
                true => icons::named("kind", Kind::Premise, "assumed".to_owned()),
                false => icons::named("kind", Kind::Use, "got by a rule".to_owned()),
            };
            let reason = (self.reason(at, fact, current, cx).font_family(mono.clone()))
                .min_w_0()
                .overflow_hidden()
                .whitespace_nowrap()
                .text_color(dim);
            let body = (div().flex().flex_1().min_w_0().gap_x_2())
                .child(formula(&fact.formula).flex_shrink_0().max_w(relative(0.8)))
                .child(reason);
            self.step(at, fact, current, cx).child(icon).child(body)
        });
        let facts: Vec<_> = facts.collect();
        let goals: Vec<Stateful<Div>> = (scope.goal.iter())
            .map(|goal| {
                (div().id(("goal", 0usize)).flex().flex_wrap().gap_x_2())
                    .child(icons::icon("kind", Kind::Goal))
                    .child(formula(goal))
            })
            .collect();
        // The checker sends no goal once it has accepted the proof's close.
        let closed = scope.goal.is_none().then(|| {
            (div().id(("goal", 0usize)).text_color(dim)).child("None: close was accepted.")
        });
        let count = goals.len();
        let goals = goals.into_iter().chain(closed).collect();
        vec![
            self.section(
                format!("Variables here ({})", variables.len()),
                variables,
                cx,
            ),
            self.section(format!("Facts in scope ({})", facts.len()), facts, cx),
            self.section(format!("Outstanding goals ({count})"), goals, cx),
        ]
    }

    pub(super) fn stepped(&mut self, cx: &mut Context<Self>) -> AnyElement {
        let (scope, stale, reached, failed) = {
            let document = self.document.read(cx);
            let stepped = document.stepped();
            let reply = stepped.as_ref().map(|stepped| stepped.reply);
            (
                reply.and_then(|reply| reply.scope.clone()),
                stepped.as_ref().is_some_and(|stepped| stepped.stale),
                reply.is_some(),
                reply.is_some_and(|reply| reply.error.is_some()),
            )
        };
        let lists = scope
            .as_ref()
            .map(|scope| self.step_lists(scope, !stale, cx))
            .unwrap_or_default();
        let document = self.document.read(cx);
        let mut notes: Notes = answer::steps_waiting(document).into_iter().collect();
        if stale {
            notes.push(("stale: from an older text".to_owned(), Tone::Warning));
        }
        match &scope {
            Some(scope) => notes.push((format!("Steps · proof of {}", scope.spec), Tone::Plain)),
            None if reached => {
                let outside = "Steps · the cursor is outside every proof Steps reached.";
                notes.push((outside.to_owned(), Tone::Muted));
                if failed {
                    let stopped =
                        "Steps stops at the first thing wrong: proofs after it are not read.";
                    notes.push((stopped.to_owned(), Tone::Muted));
                }
            }
            None => {}
        }
        div()
            .id("facts")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .child(cases::block(notes, cx))
            .children(
                lists
                    .into_iter()
                    .map(|list| list.when(stale, |list| list.opacity(0.5))),
            )
            .into_any_element()
    }
}
