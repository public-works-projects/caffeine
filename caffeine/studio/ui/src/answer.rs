//! The answer editor: the checker's verdict on the document and nothing
//! else. It is compact, for it usually lives in a short area.

use gpui_kit::{
    component::{ActiveTheme, scroll::ScrollableElement},
    prelude::*,
    *,
};
use serde_json::Value;

use crate::{
    cases::{self, Notes, Tone},
    document::{CheckState, Document},
    editor::{Editor, EditorCtx},
    icons::{self, Kind},
    reply::{Diagnostic, Reply, Spec},
};

pub struct AnswerEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    _changes: Subscription,
}

impl Editor for AnswerEditor {
    const KIND: &'static str = "answer";
    const LABEL: &'static str = "Answer";

    fn build(ctx: &EditorCtx, _: &Value, _: &mut Window, cx: &mut Context<Self>) -> Self {
        Self {
            document: ctx.document.clone(),
            focus: cx.focus_handle(),
            _changes: cx.observe(&ctx.document, |_, _, cx| cx.notify()),
        }
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).title()
    }
}

impl Focusable for AnswerEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

/// What the checker is doing now, when it has no verdict on this text.
fn waiting(state: &CheckState) -> Option<(String, Tone)> {
    match state {
        CheckState::Pending => Some(("Checking…".to_owned(), Tone::Muted)),
        CheckState::Failed(message) => {
            Some((format!("Checker unavailable: {message}"), Tone::Danger))
        }
        CheckState::Answered(_) => None,
    }
}

/// The verdict as a headline with its kind, and the diagnostic's message
/// when there is one.
fn verdict(reply: &Reply) -> (Kind, String, Option<String>) {
    let kind = match (reply.checked, reply.is_open()) {
        (true, _) => Kind::Checked,
        (false, true) => Kind::Open,
        (false, false) => Kind::Rejected,
    };
    match &reply.error {
        None => {
            let mut line = format!("{} · {}", reply.headline(), reply.summary);
            match reply.warnings.len() {
                0 => {}
                1 => line.push_str(" · 1 warning"),
                count => line.push_str(&format!(" · {count} warnings")),
            }
            (kind, line, None)
        }
        Some(error) => {
            let at = format!("line {}, column {}", error.line, error.column);
            let line = format!("{} · {at}", reply.headline());
            (kind, line, Some(error.message.clone()))
        }
    }
}

/// The warnings as a section of their own. They do not change the verdict.
fn warnings(reply: &Reply, notes: &mut Notes) {
    if !reply.warnings.is_empty() {
        let heading = format!("Warnings ({})", reply.warnings.len());
        notes.push((heading, Tone::Warning));
        let warnings = reply.warnings.iter();
        notes.extend(warnings.map(|warning| (format!("  {warning}"), Tone::Warning)));
    }
}

/// What the whole text assumes and what it leaves unfinished, set after
/// the specs, each of which says the same of itself.
fn totals(reply: &Reply) -> Vec<(Kind, String)> {
    let lists = [
        (
            Kind::Postulate,
            "Assumptions (postulates",
            &reply.postulates,
        ),
        (Kind::Todo, "Unfinished (todo", &reply.todo),
    ];
    let lists = lists.into_iter().filter(|(_, _, names)| !names.is_empty());
    let line = |(kind, heading, names): (Kind, &str, &Vec<String>)| {
        let line = format!("{heading}, {}): {}", names.len(), names.join(", "));
        (kind, line)
    };
    lists.map(line).collect()
}

/// What one spec rests on, to set after its statement.
fn rests_on(spec: &Spec) -> Vec<(Kind, String)> {
    let lists = [
        (Kind::Postulate, "assumes", &spec.postulates),
        (Kind::Todo, "unfinished", &spec.todo),
    ];
    let lists = lists.into_iter().filter(|(_, _, names)| !names.is_empty());
    let part = |(kind, word, names): (Kind, &str, &Vec<String>)| {
        (kind, format!("{word} {}", names.join(", ")))
    };
    lists.map(part).collect()
}

/// A row that starts with its kind's icon.
fn row(at: usize, kind: Kind, window: &Window) -> Stateful<Div> {
    (div().id(("row", at)).flex().flex_wrap().gap_x_2()).child(icons::icon("kind", kind, window))
}

impl AnswerEditor {
    /// Every open arm the diagnostic names, the one it is about first. A
    /// click puts the source cursor in the arm, where the facts editor has
    /// what the checker says of it. Nothing when the diagnostic names no
    /// arm at all.
    fn arms(&self, error: &Diagnostic, cx: &mut Context<Self>) -> Option<Div> {
        if error.other_arms.is_empty() && error.case.is_none() {
            return None;
        }
        let first = (error.case.as_deref(), error.line, error.column);
        let others = error.other_arms.iter();
        let others = others.map(|arm| (arm.case.as_deref(), arm.line, arm.column));
        let arms: Vec<_> = std::iter::once(first).chain(others).collect();
        let (dim, hovered) = (cx.theme().muted_foreground, cx.theme().secondary);
        let heading = format!("Open arms ({})", arms.len());
        let rows = arms
            .into_iter()
            .enumerate()
            .map(|(at, (case, line, column))| {
                let go = cx.listener(move |this, _, _, cx| {
                    this.document
                        .update(cx, |document, cx| document.go_to(line, column, cx));
                });
                let place = match case {
                    Some(case) => format!("arm {case} · line {line}, column {column}"),
                    None => format!("line {line}, column {column}"),
                };
                (div().id(("arm", at)).pl_2())
                    .cursor_pointer()
                    .hover(move |row| row.bg(hovered))
                    .on_click(go)
                    .child(place)
            });
        Some(
            (div().flex().flex_col().px_2())
                .child(div().text_color(dim).child(heading))
                .children(rows),
        )
    }
}

impl Render for AnswerEditor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let error =
            (self.document.read(cx).answered()).and_then(|answered| answered.reply.error.clone());
        let arms = error.and_then(|error| self.arms(&error, cx));
        let document = self.document.read(cx);
        let answered = document.answered();
        let mut notes: Notes = waiting(document.state()).into_iter().collect();
        let mut headline = None;
        // The spec whose proof was begun and is still open.
        let mut unfinished = None;
        // After the headline and the open arms: the area is short and the
        // message is long.
        let mut after = Notes::new();
        if let Some(answered) = &answered {
            if answered.stale {
                notes.push(("stale: from an older text".to_owned(), Tone::Warning));
            }
            let (kind, line, message) = verdict(answered.reply);
            let color = match kind {
                Kind::Checked => cx.theme().success,
                _ => cx.theme().danger,
            };
            headline = Some(
                row(0, kind, window)
                    .px_2()
                    .pt_1()
                    .text_color(color)
                    .child(line),
            );
            let open = (answered.reply.error.as_ref()).filter(|_| answered.reply.is_open());
            unfinished = open.and_then(|error| error.theorem.clone());
            after.extend(message.map(|message| (message, Tone::Plain)));
            warnings(answered.reply, &mut after);
        }
        let unfinished = unfinished.map(|spec: String| {
            (row(1, Kind::Unfinished, window).px_2())
                .child(format!("spec {spec} · proof unfinished"))
        });
        let (mono, dim) = (
            cx.theme().mono_font_family.clone(),
            cx.theme().muted_foreground,
        );
        let totals = answered.iter().flat_map(|answered| totals(answered.reply));
        let totals = totals
            .enumerate()
            .map(|(at, (kind, line))| row(at, kind, window).child(line));
        let totals: Vec<_> = totals.collect();
        let specs = answered.iter().flat_map(|answered| &answered.reply.specs);
        let specs = specs.enumerate().map(|(at, spec)| {
            let statement = div()
                .font_family(mono.clone())
                .child(spec.statement.clone());
            let rests = rests_on(spec)
                .into_iter()
                .enumerate()
                .map(|(at, (kind, rests))| {
                    row(at, kind, window).gap_x_1().text_color(dim).child(rests)
                });
            // Every spec the reply lists has a proof that was checked.
            row(at, Kind::Proved, window)
                .child(format!("spec {}", spec.name))
                .child(statement)
                .children(rests)
        });
        let specs: Vec<_> = specs.collect();
        let stale = answered.as_ref().is_some_and(|answered| answered.stale);
        div()
            .id("answer")
            .track_focus(&self.focus)
            .size_full()
            .text_xs()
            .when(stale, |pane| pane.opacity(0.5))
            .when(!notes.is_empty(), |pane| {
                pane.child(cases::block(notes, cx).border_b_0())
            })
            .children(headline)
            .children(unfinished)
            .children(arms)
            .when(!after.is_empty(), |pane| {
                pane.child(cases::block(after, cx).border_b_0())
            })
            .child(div().flex().flex_col().px_2().children(specs))
            .child(div().flex().flex_col().px_2().py_1().children(totals))
            // The area is often short: the bar shows there is more below.
            .overflow_y_scrollbar()
    }
}
