//! The facts: the state coming into the cursor
//! as Steps reports it. What holds comes first and where it came from
//! after it; a fact points out its own line and, more faintly, what it
//! was got from.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use super::{FactsEditor, Key};
use crate::{
    answer,
    cases::{self, Notes, Tone},
    focus::Span,
    icons::{self, Kind},
    steps::Scope,
};

impl FactsEditor {
    /// What the row `key` does as the pointer comes over it and leaves:
    /// it points out `span` in the text and, more faintly, the places in
    /// `with`. The row the pointer goes to is told before the row it
    /// leaves, so a row lets go only of what is still its own.
    fn pointing(
        &self,
        key: Key,
        span: Span,
        with: Vec<Span>,
        cx: &mut Context<Self>,
    ) -> Box<dyn Fn(&bool, &mut Window, &mut App)> {
        Box::new(cx.listener(move |this, over: &bool, _, cx| {
            let (span, with) = match (*over, this.over == Some(key)) {
                (true, _) => (Some(span), &with[..]),
                (false, true) => (None, &[][..]),
                (false, false) => return,
            };
            this.over = over.then_some(key);
            this.document
                .update(cx, |document, cx| document.hover_with(span, with, cx));
        }))
    }

    /// A row that is a place in the text: it points the place out under
    /// the pointer and puts the source cursor there when clicked.
    pub(super) fn leading(
        &self,
        key: Key,
        span: Option<Span>,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let to = span.map_or(0, |span| span.start);
        self.leading_to(key, span, to, Vec::new(), cx)
    }

    /// The same, pointing out more faintly the places in `with` and
    /// putting the source cursor at the byte `to` when clicked.
    pub(super) fn leading_to(
        &self,
        key: Key,
        span: Option<Span>,
        to: usize,
        with: Vec<Span>,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let row = div().id(key).flex().flex_wrap().gap_x_2();
        let Some(span) = span else {
            return row;
        };
        let over = self.pointing(key, span, with, cx);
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

    fn step_lists(&self, scope: &Scope, current: bool, cx: &mut Context<Self>) -> Vec<Div> {
        let (mono, dim) = {
            let theme = cx.theme();
            (theme.mono_font_family.clone(), theme.muted_foreground)
        };
        let variables = scope.parameters.iter().enumerate().map(|(at, parameter)| {
            let row = ("variable", at);
            (self.leading(row, parameter.span.filter(|_| current), cx))
                .font_family(mono.clone())
                .child(format!("{}:", parameter.name))
                .child(div().text_color(dim).child(parameter.sort.clone()))
        });
        let variables: Vec<_> = variables.collect();
        // What an `allow` offers to the search at the cursor, each
        // leading to its `allow`.
        let allows = scope.allows.iter().enumerate().map(|(at, allow)| {
            let row = ("allow", at);
            (self.leading(row, Some(allow.span).filter(|_| current), cx))
                .child(icons::icon("kind", Kind::Allowed))
                .child(div().font_family(mono.clone()).child(allow.name.clone()))
        });
        let allows: Vec<_> = allows.collect();
        let heading = format!("Allowed specs in force ({})", allows.len());
        let allows = self.section(heading, allows, cx);
        // The facts and goals are the checker's tree of them.
        let tree = scope.tree.as_ref().map(|tree| self.tree(tree, current, cx));
        // What a `terminates` asks is a note and no goal: it has its own
        // list, and is not counted with the goals.
        let asked = scope.tree.iter().flat_map(|tree| &tree.terminates);
        let asked = asked.enumerate().map(|(at, one)| {
            let row = ("terminates", at);
            let kind = match one.met {
                true => Kind::Checked,
                false => Kind::Remark,
            };
            (self.leading(row, Some(one.span).filter(|_| current), cx))
                .child(icons::icon("kind", kind))
                .child(div().font_family(mono.clone()).child(one.call.clone()))
                .child(
                    div()
                        .min_w_0()
                        .max_w_full()
                        .text_color(dim)
                        .child(one.said().to_owned()),
                )
        });
        let asked: Vec<_> = asked.collect();
        let asked = (!asked.is_empty()).then(|| {
            let heading = format!("Asked by terminates ({}), notes only", asked.len());
            self.section(heading, asked, cx)
        });
        let heading = format!("Variables here ({})", variables.len());
        let variables = self.section(heading, variables, cx);
        [variables]
            .into_iter()
            .chain(tree)
            .chain(asked)
            .chain([allows])
            .collect()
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
            Some(scope) => {
                let named = cases::subject(document);
                let named = named.map_or_else(|| scope.spec.clone(), |named| named.to_string());
                notes.push((format!("Steps · proof of {named}"), Tone::Plain));
                if scope.cut > 0 {
                    let rows = match scope.cut {
                        1 => "1 row is".to_owned(),
                        count => format!("{count} rows are"),
                    };
                    let cut = format!("{rows} cut short: the proof is too long to show in full.");
                    notes.push((cut, Tone::Warning));
                }
            }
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
