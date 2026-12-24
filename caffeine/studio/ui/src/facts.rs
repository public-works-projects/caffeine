//! The facts editor: what is in scope where the source cursor is, as the
//! language reports it for that cursor. When the checker's open goal is in
//! the focus, the ground constraints the kernel retained for it follow;
//! they are what it kept, not a counterexample to the source.

mod scope;
mod steps;
mod tree;

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::Value;

use crate::{
    cases::{self, Notes, Tone},
    document::{CheckState, Document, Standing},
    editor::{Editor, EditorCtx},
    focus::{Focus, Span},
    reply::{Assignment, Diagnostic, Reply},
};

pub struct FactsEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    /// The places of the row and of the link in it that the pointer is
    /// over. The link's is the one pointed out while it is over both.
    over: (Option<Span>, Option<Span>),
    _changes: Subscription,
}

impl Editor for FactsEditor {
    const KIND: &'static str = "facts";
    const LABEL: &'static str = "Facts here";

    fn build(ctx: &EditorCtx, _: &Value, _: &mut Window, cx: &mut Context<Self>) -> Self {
        Self {
            document: ctx.document.clone(),
            focus: cx.focus_handle(),
            over: (None, None),
            _changes: cx.observe(&ctx.document, |_, _, cx| cx.notify()),
        }
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).title()
    }

    fn subject(&self, cx: &App) -> Option<SharedString> {
        cases::subject(self.document.read(cx))
    }
}

impl Focusable for FactsEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

/// The diagnostic of an open goal, which is the one that names a theorem.
fn open_goal(reply: &Reply) -> Option<&Diagnostic> {
    reply.error.as_ref().filter(|error| error.theorem.is_some())
}

/// The open goal the checker reports in the focus: the one its diagnostic
/// is about, or another open arm that diagnostic lists. With no focus, the
/// one it is about.
fn here(reported: &Diagnostic, focus: Option<&Focus>) -> Option<Diagnostic> {
    let Some(focus) = focus else {
        return Some(reported.clone());
    };
    let spec = reported.theorem.as_deref().unwrap_or_default();
    if focus.holds(spec, reported.case.as_deref()) {
        return Some(reported.clone());
    }
    let arms = reported.other_arms.iter();
    let arm = arms
        .into_iter()
        .find(|arm| focus.holds(spec, arm.case.as_deref()))?;
    Some(Diagnostic {
        line: arm.line,
        column: arm.column,
        message: arm.message.clone(),
        theorem: reported.theorem.clone(),
        case: arm.case.clone(),
        assignment: arm.assignment.clone(),
        other_arms: Vec::new(),
    })
}

/// Said when no open goal the checker reports is in the focus.
fn away(goal: &Diagnostic, focus: &str) -> (String, Tone) {
    let mut place = format!("spec {}", goal.theorem.as_deref().unwrap_or_default());
    if let Some(case) = &goal.case {
        place.push_str(&format!(", arm {case}"));
    }
    let line = format!("No open goal is reported in {focus}. The reported one is in {place}.");
    (line, Tone::Muted)
}

/// The header strip: which goal, how many rows, and the reply's qualifiers.
fn strip(goal: &Diagnostic, notes: &mut Notes) {
    let mut line = format!(
        "Open goal · spec {}",
        goal.theorem.as_deref().unwrap_or_default()
    );
    if let Some(case) = &goal.case {
        line.push_str(&format!(", arm {case}"));
    }
    let Some(assignment) = &goal.assignment else {
        // Constraints may be retained with no assignment to show for them.
        // What the goal still needs is the answer editor's to say.
        notes.push((line, Tone::Plain));
        notes.push(("No assignment to display.".to_owned(), Tone::Muted));
        return;
    };
    line.push_str(&format!(" · rows {}", assignment.values.len()));
    if assignment.partial_datatypes {
        line.push_str(" · datatypes partial");
    }
    if assignment.truncated {
        line.push_str(" · truncated");
    }
    notes.push((line, Tone::Plain));
    let caveat = "Retained ground constraints, not a counterexample to the source.";
    notes.push((caveat.to_owned(), Tone::Muted));
}

/// Two tight columns: the rendered term and its Boolean value.
fn table(assignment: &Assignment, cx: &App) -> Div {
    let theme = cx.theme();
    let rows = assignment.values.iter().map(|item| {
        let (value, color) = match item.value {
            true => ("true", theme.success),
            false => ("false", theme.danger),
        };
        div()
            .flex()
            .gap_3()
            .child(div().flex_1().min_w_0().child(item.term.clone()))
            .child(div().flex_none().text_color(color).child(value))
    });
    div()
        .flex()
        .flex_col()
        .px_2()
        .py_1()
        .font_family(theme.mono_font_family.clone())
        .children(rows)
}

/// Where the cursor stands, when it is not simply in a proof.
fn standing(document: &Document, notes: &mut Notes) {
    match document.standing() {
        Standing::Inside => {}
        Standing::Unasked if document.scope().is_none() => {
            notes.push(("Place the cursor in a proof.".to_owned(), Tone::Muted));
        }
        Standing::Unasked => {}
        Standing::Outside => {
            let kept = match document.focus() {
                Some(focus) => format!("Cursor outside a proof. Kept: {}.", focus.label()),
                None => "Cursor outside a proof.".to_owned(),
            };
            notes.push((kept, Tone::Muted));
        }
        Standing::Unavailable(error) => {
            notes.push(("Scope unavailable".to_owned(), Tone::Danger));
            notes.push((error.clone(), Tone::Plain));
        }
    }
    if document.scope().is_some() && !document.scope_current() {
        notes.push((
            "stale: the scope is from an older text".to_owned(),
            Tone::Warning,
        ));
    }
    if let Some(error) = document.scope().and_then(|scope| scope.error.as_ref()) {
        notes.push((
            "A step was rejected. What follows is the state it was given.".to_owned(),
            Tone::Danger,
        ));
        notes.push((error.clone(), Tone::Plain));
    }
}

impl Render for FactsEditor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        if self.document.read(cx).steps() {
            return self.stepped(cx);
        }
        self.usual(window, cx).into_any_element()
    }
}

impl FactsEditor {
    /// The facts as the default checker's language reports them.
    fn usual(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let (scope, old) = {
            let document = self.document.read(cx);
            let scope = document.scope().cloned();
            (
                scope,
                document.scope().is_some() && !document.scope_current(),
            )
        };
        let lists = scope
            .map(|scope| self.lists(&scope, cx))
            .unwrap_or_default();
        let document = self.document.read(cx);
        let mut notes = Notes::new();
        standing(document, &mut notes);
        let answered = document.answered();
        match document.state() {
            CheckState::Pending => notes.push(("Checking…".to_owned(), Tone::Muted)),
            CheckState::Failed(message) => {
                notes.push((format!("Checker unavailable: {message}"), Tone::Danger));
            }
            CheckState::Answered(_) => {}
        }
        let stale = answered.as_ref().is_some_and(|answered| answered.stale);
        let reported = answered
            .as_ref()
            .and_then(|answered| open_goal(answered.reply));
        let focus = document.focus();
        let goal = reported.and_then(|reported| here(reported, focus));
        let goal = goal.as_ref();
        // A goal outside the focus is said to be elsewhere, not shown.
        let elsewhere = reported.zip(focus).filter(|_| goal.is_none());
        let mut open = Notes::new();
        match (goal, elsewhere) {
            (Some(goal), _) => strip(goal, &mut open),
            (None, Some((goal, focus))) => open.push(away(goal, &focus.label())),
            (None, None) if answered.is_some() => {
                open.push(("No open goal.".to_owned(), Tone::Muted));
            }
            (None, None) => {}
        }
        let assignment = goal.and_then(|goal| goal.assignment.as_ref());
        div()
            .id("facts")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .when(!notes.is_empty(), |pane| {
                pane.child(cases::block(notes, cx))
            })
            .children(
                lists
                    .into_iter()
                    .map(|list| list.when(old, |list| list.opacity(0.5))),
            )
            .child(cases::block(open, cx).when(stale, |block| block.opacity(0.5)))
            .children(
                assignment.map(|assignment| {
                    table(assignment, cx).when(stale, |table| table.opacity(0.5))
                }),
            )
    }
}
