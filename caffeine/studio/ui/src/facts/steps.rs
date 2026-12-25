//! The facts: the state coming into the cursor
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
    steps::{Fact, Goal, Scope},
};

impl FactsEditor {
    /// A fact's row. While it is a place in the text as it stands, it
    /// answers the pointer.
    fn step(&self, at: usize, fact: &Fact, current: bool, cx: &mut Context<Self>) -> Stateful<Div> {
        let row = div().id(("step", at)).flex().flex_wrap().gap_x_2();
        if !current {
            return row;
        }
        let (span, with) = (fact.span, fact.inputs());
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

    /// Where a fact came from, as the line has it: `assume`, or `by` and
    /// what the line gives after it, whatever kind of step that is. Where
    /// the checker names a rule among the inputs, the reason leads to its
    /// declaration.
    fn reason(
        &self,
        at: usize,
        (fact, whole): (&Fact, Option<&Fact>),
        current: bool,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let reason = div().id(("reason", at));
        if fact.assumed() {
            return reason.child(fact.reason.clone());
        }
        // A part of a conjunction came from the whole, on the same line.
        if let Some(whole) = whole {
            return reason.child(format!("from {}", whole.formula));
        }
        let rule: Option<Span> = fact.rule().filter(|_| current);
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

    /// A row that is a place in the text: it points the place out under
    /// the pointer and puts the source cursor there when clicked.
    pub(super) fn leading(
        &self,
        row: Stateful<Div>,
        span: Option<Span>,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        self.leading_with(row, span, Vec::new(), cx)
    }

    /// The same, pointing out more faintly the places in `with`.
    pub(super) fn leading_with(
        &self,
        row: Stateful<Div>,
        span: Option<Span>,
        with: Vec<Span>,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let to = span.map_or(0, |span| span.start);
        self.leading_to(row, span, to, with, cx)
    }

    /// The same, putting the source cursor at the byte `to` when clicked.
    pub(super) fn leading_to(
        &self,
        row: Stateful<Div>,
        span: Option<Span>,
        to: usize,
        with: Vec<Span>,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let Some(span) = span else {
            return row;
        };
        let over = cx.listener(move |this, over: &bool, _, cx| {
            this.over.0 = over.then_some(span);
            let (span, with) = (this.over.0, if *over { &with[..] } else { &[] });
            this.document
                .update(cx, |document, cx| document.hover_with(span, with, cx));
        });
        let go = cx.listener(move |this, _, _, cx| {
            this.document
                .update(cx, |document, cx| document.go_to_offset(to, cx));
        });
        let hovered = cx.theme().secondary;
        row.cursor_pointer()
            .hover(move |row| row.bg(hovered))
            .on_hover(over)
            .on_click(go)
    }

    /// The row of a goal that is met: it points out what meets it under
    /// the pointer, and keeps pointing when clicked.
    fn met(&self, row: Stateful<Div>, spans: Vec<Span>, cx: &mut Context<Self>) -> Stateful<Div> {
        let Some((&first, rest)) = spans.split_first() else {
            return row;
        };
        let (rest, more) = (rest.to_vec(), rest.to_vec());
        let over = cx.listener(move |this, over: &bool, _, cx| {
            this.over.0 = over.then_some(first);
            let (span, with) = (this.over.0, if *over { &rest[..] } else { &[] });
            this.document
                .update(cx, |document, cx| document.hover_with(span, with, cx));
        });
        let keep = cx.listener(move |this, _, _, cx| {
            this.document
                .update(cx, |document, cx| document.pin_with(first, &more, cx));
        });
        let hovered = cx.theme().secondary;
        row.cursor_pointer()
            .hover(move |row| row.bg(hovered))
            .on_hover(over)
            .on_click(keep)
    }

    /// A fact's row: what holds, then where it came from, stepped back.
    pub(super) fn fact_row(
        &self,
        at: usize,
        (fact, whole): (&Fact, Option<&Fact>),
        current: bool,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let (mono, dim) = {
            let theme = cx.theme();
            (theme.mono_font_family.clone(), theme.muted_foreground)
        };
        // Whatever was not assumed was got from earlier lines by a
        // step the checker accepted, of a kind it names and may add to.
        let icon = match (fact.assumed(), whole) {
            (true, _) => icons::named("kind", Kind::Supposition, "assumed".to_owned()),
            (false, Some(whole)) => icons::named("kind", Kind::Use, fact.part_of(whole)),
            (false, None) => icons::named("kind", Kind::Use, fact.how()),
        };
        let reason = self.reason(at, (fact, whole), current, cx);
        let reason = (reason.font_family(mono.clone()))
            .min_w_0()
            .overflow_hidden()
            .whitespace_nowrap()
            .text_color(dim);
        let formula = div().font_family(mono).child(fact.formula.clone());
        let body = (div().flex().flex_1().min_w_0().gap_x_2())
            .child(formula.flex_shrink_0().max_w(relative(0.8)))
            .child(reason);
        self.step(at, fact, current, cx).child(icon).child(body)
    }

    /// A goal's row: the target while it is unmet, leading to `lead`;
    /// the tick and what meets it once it is met.
    pub(super) fn goal_row(
        &self,
        at: usize,
        goal: &Goal,
        lead: Option<Span>,
        current: bool,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let (mono, dim) = {
            let theme = cx.theme();
            (theme.mono_font_family.clone(), theme.muted_foreground)
        };
        let formula = div().font_family(mono.clone()).child(goal.formula.clone());
        let row = div().id(("goal", at)).flex().flex_wrap().gap_x_2();
        if !goal.met {
            return (self.leading(row, lead.filter(|_| current), cx))
                .child(icons::icon("kind", Kind::Goal))
                .child(formula);
        }
        let found = goal.found().unwrap_or_else(|| "met".to_owned());
        let by: Vec<&str> = (goal.witnesses.iter())
            .map(|witness| witness.formula.as_str())
            .collect();
        let by = (!by.is_empty()).then(|| {
            (div().font_family(mono).text_color(dim)).child(format!("met by {}", by.join(", ")))
        });
        let spans: Vec<Span> = goal.witnesses.iter().map(|witness| witness.span).collect();
        (self.met(row, if current { spans } else { Vec::new() }, cx))
            .child(icons::named("kind", Kind::Checked, found))
            .child(formula.text_color(dim))
            .children(by)
    }

    fn step_lists(&self, scope: &Scope, current: bool, cx: &mut Context<Self>) -> Vec<Div> {
        let (mono, dim) = {
            let theme = cx.theme();
            (theme.mono_font_family.clone(), theme.muted_foreground)
        };
        let variables = scope.parameters.iter().enumerate().map(|(at, parameter)| {
            let row = div().id(("variable", at)).flex().flex_wrap().gap_x_2();
            (self.leading(row, parameter.span.filter(|_| current), cx))
                .font_family(mono.clone())
                .child(format!("{}:", parameter.name))
                .child(div().text_color(dim).child(parameter.sort.clone()))
        });
        let variables: Vec<_> = variables.collect();
        // What an `allow` offers to the search at the cursor, each
        // leading to its `allow`.
        let allows = scope.allows.iter().enumerate().map(|(at, allow)| {
            let row = div().id(("allow", at)).flex().flex_wrap().gap_x_2();
            (self.leading(row, Some(allow.span).filter(|_| current), cx))
                .child(icons::icon("kind", Kind::Allowed))
                .child(div().font_family(mono.clone()).child(allow.name.clone()))
        });
        let allows: Vec<_> = allows.collect();
        let heading = format!("Allowed specs in force ({})", allows.len());
        let allows = self.section(heading, allows, cx);
        // The tree, where the checker sends one, takes the place of both lists.
        if let Some(tree) = &scope.tree {
            let heading = format!("Variables here ({})", variables.len());
            return vec![
                self.section(heading, variables, cx),
                self.tree(tree, current, cx),
                allows,
            ];
        }
        let facts = scope
            .facts
            .iter()
            .enumerate()
            .map(|(at, fact)| self.fact_row(at, (fact, scope.whole(fact)), current, cx));
        let facts: Vec<_> = facts.collect();
        // One close checks every part of the goal: each is listed, and
        // one that is met already says what meets it. A checker that
        // sends no parts has the whole goal as its one row.
        let whole = [Goal {
            formula: scope.goal.clone().unwrap_or_default(),
            met: false,
            witnesses: Vec::new(),
        }];
        let parts = match (scope.goals.is_empty(), &scope.goal) {
            (true, Some(_)) => &whole[..],
            _ => &scope.goals[..],
        };
        let count = parts.iter().filter(|goal| !goal.met).count();
        let goals: Vec<Stateful<Div>> = (parts.iter().enumerate())
            .map(|(at, goal)| self.goal_row(at, goal, scope.goal_span, current, cx))
            .collect();
        // The checker sends no goal once it has accepted the proof's close.
        let closed = scope.goal.is_none().then(|| {
            (div().id(("goal", 0usize)).text_color(dim)).child("None: close was accepted.")
        });
        let goals = goals.into_iter().chain(closed).collect();
        vec![
            self.section(
                format!("Variables here ({})", variables.len()),
                variables,
                cx,
            ),
            self.section(format!("Facts in scope ({})", facts.len()), facts, cx),
            self.section(format!("Outstanding goals ({count})"), goals, cx),
            allows,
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
