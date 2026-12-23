//! The suggestions editor: what Z3 found for each case that is not checked,
//! and one button that inserts the lines when replay accepted them.

use gpui_kit::{
    component::{
        ActiveTheme, Sizable,
        button::{Button, ButtonVariants},
    },
    prelude::*,
    *,
};
use serde_json::Value;

mod arithmetic;

use crate::{
    cases::{self, Tone},
    document::Document,
    editor::{Editor, EditorCtx},
    icons::{self, Kind},
    suggestion::{ArithmeticOrigin, Case, Suggestion},
    trace::{Step, Trace},
};

pub struct SuggestionsEditor {
    document: Entity<Document>,
    focus: FocusHandle,
    _changes: Subscription,
}

impl Editor for SuggestionsEditor {
    const KIND: &'static str = "suggestions";
    const LABEL: &'static str = "Suggestions";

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

    fn subject(&self, cx: &App) -> Option<SharedString> {
        cases::subject(self.document.read(cx))
    }
}

impl Focusable for SuggestionsEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

/// Where the reply says the proposed arithmetic line came from. A kind this
/// file does not know is named, not explained.
fn came_from(origin: &ArithmeticOrigin) -> String {
    match (origin.kind.as_str(), origin.event) {
        ("solver", Some(event)) => {
            format!(
                "The arith lines were made from event {} of Z3, below.",
                event + 1
            )
        }
        ("source", _) => "The arith lines were found by Caffeine from the text, not from \
                          anything Z3 reported."
            .to_owned(),
        (kind, _) => format!("The arith line has an origin of kind {kind}."),
    }
}

/// One case: its verdict and counts on a line, then its lines and notes.
/// The accepted guard of a split the language made by itself for the page,
/// when its lines are such a split: the page's steps then have a rebuilding
/// that was accepted in the form of a conditional. The guard is the step
/// nested in it that tried a guard and had it accepted, when it is kept.
fn own_split<'a>(case: &Case, trace: &'a Trace) -> Option<Option<&'a Step>> {
    let rebuilt = case.trace_steps.iter().copied().find(|step| {
        trace.steps.get(*step).is_some_and(|step| {
            (step.kind == "reconstruction" && step.outcome == "accepted")
                && step.output.get("form").and_then(Value::as_str) == Some("conditional")
        })
    })?;
    let mut guards = trace.steps.iter().enumerate().filter(|(at, step)| {
        step.kind == "recursive_guard" && step.outcome == "accepted" && trace.within(*at, rebuilt)
    });
    Some(guards.next().map(|(_, step)| step))
}

fn case_block(
    (case, at): (&Case, usize),
    // Replay accepted the proposal the page's lines are part of.
    accepted: bool,
    trace: Option<&Trace>,
    document: &Entity<Document>,
    cx: &App,
) -> Div {
    // What the page is after: a statement on the way, or the arm's result.
    let after_what = match (&case.decrease, case.check_index) {
        (Some(_), _) => Kind::Decrease,
        (None, Some(_)) => Kind::StatementGoal,
        (None, None) => Kind::Goal,
    };
    let theme = cx.theme();
    // How the page was come by. Lines without a solver's answer are the
    // language's own; no lines and no answer is a page nothing was tried for.
    let (by, verdict) = match (case.solver.is_empty(), case.lines.is_empty()) {
        (false, _) => (Some(Kind::BySolver), case.solver.as_str()),
        (true, false) => (Some(Kind::ByCaffeine), "found by Caffeine, no Z3 call"),
        (true, true) => (None, "Z3 was not asked"),
    };
    let heading = format!(
        "{} · observations {} · snapshots {}",
        cases::label(case),
        case.observations.len(),
        case.snapshots.len()
    );
    let split = trace.and_then(|trace| own_split(case, trace));
    let by = by.map(|by| icons::icon("by", by));
    let verdict = match split {
        // Z3 was asked before the split and its answer is about that query.
        Some(_) => format!("Z3 on the query before the split: {verdict}"),
        None => verdict.to_owned(),
    };
    let verdict = (div().flex().gap_x_2()).children(by).child(verdict);
    let split = split.map(|guard| {
        let part = |key: &str| guard.and_then(|guard| guard.input.get(key)?.as_str());
        let mono = theme.mono_font_family.clone();
        (div().flex().flex_wrap().gap_x_2())
            .child(icons::icon("split", Kind::ByCaffeine))
            .child("The split was found by Caffeine's fallback, no further Z3 call")
            .children(part("guard").map(|guard| div().font_family(mono).child(guard.to_owned())))
            .children(part("source").map(|source| format!("from {source}")))
    });
    // What a use waits for, in the language's words, and where the use is.
    let decrease = case.decrease.as_ref().map(|decrease| {
        let place = match (decrease.line, decrease.column) {
            (Some(line), Some(column)) => format!(" at line {line}, column {column}"),
            _ => String::new(),
        };
        (div().flex().flex_wrap().gap_x_2())
            .child(format!("The use{place} needs this checked before it:"))
            .child(
                div()
                    .font_family(theme.mono_font_family.clone())
                    .child(decrease.statement.clone()),
            )
    });
    let after = (!case.dependencies.is_empty()).then(|| {
        format!(
            "After the lines suggested for {}",
            case.dependencies.join(", ")
        )
    });
    let lines = case.lines.iter().map(|line| div().child(line.clone()));
    // Lines made from the text alone are the language's own finding,
    // whatever Z3 answered about the query.
    let origin = (case.arithmetic_origin.as_ref()).map(|origin| {
        let by = match origin.kind.as_str() {
            "source" => Some(Kind::ByCaffeine),
            "solver" => Some(Kind::BySolver),
            _ => None,
        };
        (div().flex().gap_x_2())
            .text_color(theme.muted_foreground)
            .children(by.map(|by| icons::icon("origin", by)))
            .child(came_from(origin))
    });
    let evidence = arithmetic::block(case, at, accepted, document, cx);
    let notes = case.notes.iter().map(|note| div().child(note.clone()));
    // Why Z3 was not asked, when the language says: the query's warnings,
    // as given. The Query view has them for a page that was asked.
    let unasked = case.solver.is_empty().then_some(&case.warnings);
    let warnings = (unasked.into_iter().flatten())
        .map(|warning| div().text_color(theme.warning).child(warning.clone()));
    div()
        .flex()
        .flex_col()
        .child(
            // The icon keeps its place when the words wrap.
            (div().flex().gap_x_2())
                .child(icons::icon("kind", after_what))
                .child(
                    (div().flex().flex_wrap().gap_x_2().min_w_0().flex_1())
                        .child(heading)
                        .child(verdict)
                        .children(cases::raw_answer(case).map(|(raw, _)| cases::raw(raw, cx))),
                ),
        )
        .children(split)
        .children(decrease)
        .children(after.map(|after| div().text_color(theme.muted_foreground).child(after)))
        .child(
            div()
                .flex()
                .flex_col()
                .pl_2()
                .font_family(theme.mono_font_family.clone())
                .children(lines),
        )
        .children(origin)
        .children(evidence)
        .child(
            div()
                .flex()
                .flex_col()
                .text_color(theme.muted_foreground)
                .children(notes),
        )
        .child(div().flex().flex_col().children(warnings))
        .child(leftovers(case, cx))
}

/// What the proposal did not use and what could not be put as Caffeine:
/// permissions it did not need, and events, each with its reason.
fn leftovers(case: &Case, cx: &App) -> Div {
    let theme = cx.theme();
    let unused = case.unused_allows.iter().flatten();
    let unused: Vec<String> = unused
        .map(|allow| format!("allow {} (line {})", allow.name, allow.line))
        .collect();
    let permissions = (!unused.is_empty()).then(|| {
        let text = format!(
            "Unused permissions ({}): {}",
            unused.len(),
            unused.join(", ")
        );
        div().text_color(theme.warning).child(text)
    });
    let lists = [
        ("Untranslated instances", &case.untranslatable_events),
        ("Events put aside", &case.unused_events),
    ];
    let events = lists.into_iter().filter(|(_, list)| !list.is_empty());
    let events = events.map(|(heading, list)| {
        let rows = list.iter().map(|event| {
            // Without the reply's own words, the event's sentence stands in.
            let said =
                (event.message.clone()).or_else(|| case.observations.get(event.index).cloned());
            (div().flex().gap_x_2())
                .child(cases::raw(
                    format!("{:>4} {}", event.index + 1, event.reason),
                    cx,
                ))
                .child(said.unwrap_or_else(|| "no such observation".to_owned()))
        });
        (div().flex().flex_col())
            .child(format!("{heading} ({})", list.len()))
            .child(div().flex().flex_col().pl_2().children(rows))
    });
    (div().flex().flex_col().text_color(theme.muted_foreground))
        .children(permissions)
        .children(events)
}

impl SuggestionsEditor {
    /// Whether replay accepted the lines, and when it did and the reply is
    /// for the text as it stands, the one button that inserts them all.
    fn outcome(&self, reply: &Suggestion, stale: bool, cx: &mut Context<Self>) -> Div {
        let theme = cx.theme();
        let row = div().flex().items_center().gap_2();
        if self.document.read(cx).inspection() {
            let leave = cx.listener(|this, _, _, cx| {
                this.document
                    .update(cx, |document, cx| document.leave_inspection(cx));
            });
            let button = Button::new("leave")
                .xsmall()
                .label("Return to the Source text");
            return row.child(button.on_click(leave));
        }
        if reply.proposal.is_none() {
            let none = "No proposal: replay accepted no complete source.";
            return row.text_color(theme.muted_foreground).child(none);
        }
        let row = row.child(
            div()
                .text_color(theme.success)
                .child("Replay accepts these lines."),
        );
        if stale {
            return row;
        }
        let insert = cx.listener(|this, _, _, cx| {
            this.document
                .update(cx, |document, cx| document.accept_proposal(cx));
        });
        row.child(
            Button::new("insert")
                .xsmall()
                .primary()
                .label("Insert these lines")
                .on_click(insert),
        )
    }
}

impl Render for SuggestionsEditor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        // Nothing of the other checker's is shown while Steps is chosen.
        if self.document.read(cx).steps() {
            return cases::beside_steps(&self.focus, cases::NO_Z3, cx);
        }
        self.usual(window, cx).into_any_element()
    }
}

impl SuggestionsEditor {
    /// The view while the default checker is the one chosen.
    fn usual(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let document = self.document.clone();
        let document = document.read(cx);
        let mut notes = cases::standing(document);
        let observed = document.observed();
        // A session failure has said this already, in the failure's place.
        let told = observed.iter().filter(|seen| seen.reply.error.is_none());
        notes.extend(told.flat_map(|seen| cases::submitted(&seen.reply)));
        let open: Vec<(&Case, usize)> = (observed.iter())
            .flat_map(|observed| observed.reply.cases.iter().enumerate())
            .map(|(at, case)| (case, at))
            .filter(|(case, _)| !case.checked)
            .collect();
        let failed = observed.iter().any(|seen| seen.reply.error.is_some());
        if observed.is_some() && open.is_empty() && !failed {
            notes.push(("No case is open.".to_owned(), Tone::Muted));
        }
        let focus = document.focus();
        let chosen = document.chosen().1;
        let accepted = observed
            .as_ref()
            .is_some_and(|observed| observed.reply.proposal.is_some());
        let trace = observed
            .as_ref()
            .and_then(|observed| observed.reply.trace.as_ref());
        let blocks: Vec<Div> = (open.iter())
            .map(|&(case, at)| {
                // A page chosen for every view is the one marked.
                let held = match chosen {
                    Some(chosen) => Some(chosen.is(case)),
                    None => focus.map(|focus| focus.holds(&case.theorem, Some(&case.name))),
                };
                let block = case_block((case, at), accepted, trace, &self.document, cx);
                cases::marked(block, held, cx)
            })
            .collect();
        let stale = observed.as_ref().is_some_and(|observed| observed.stale);
        let reply = observed
            .map(|observed| observed.reply.clone())
            .filter(|_| !blocks.is_empty());
        let outcome = reply.map(|reply| self.outcome(&reply, stale, cx));
        let body = (div().flex().flex_col().gap_1().px_2().py_1())
            .when(stale, |body| body.opacity(0.5))
            .children(blocks)
            .children(outcome);
        div()
            .id("suggestions")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .child(cases::block(notes, cx))
            .child(body)
    }
}
