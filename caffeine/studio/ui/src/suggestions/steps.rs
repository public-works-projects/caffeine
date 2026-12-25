//! The suggestions: the lines the Steps writer
//! proposes for a proof that is still open. On each line what Z3 reported
//! and what Caffeine made of it are kept apart, each under the icon of
//! who did it; that Steps checked the whole proposal is said once, by the
//! action that inserts it.

use gpui_kit::{
    component::{
        ActiveTheme, Sizable,
        button::{Button, ButtonVariants},
    },
    prelude::*,
    *,
};

use super::SuggestionsEditor;
use crate::{
    cases::{self, Tone},
    icons::{self, Kind},
    suggestion::{Case, Suggestion, Written},
};

/// What Z3 reported for a line, in plain words.
fn observed(line: &Written) -> Option<String> {
    let seen = line.observed.as_ref()?;
    Some(match seen.arguments.is_empty() {
        true => format!("Z3 used {}", seen.rule),
        false => format!("Z3 applied {} to {}", seen.rule, seen.arguments.join(", ")),
    })
}

/// What Caffeine made for a line, in plain words.
fn constructed(line: &Written) -> String {
    let Some(made) = &line.constructed else {
        return format!("Caffeine wrote {}", line.text);
    };
    // The kinds of line Caffeine makes without a report from Z3 for the
    // line itself are named by the word the language has for them.
    let named = ["clash", "equivalence", "cover", "residual", "identity"];
    if let Some(kind) = named.iter().find(|kind| **kind == made.kind) {
        return match made.premises.is_empty() {
            true => format!("{kind}: Caffeine worked out {}", made.formula),
            false => {
                let from = made.premises.join(", ");
                format!("{kind}: Caffeine worked out {} from {from}", made.formula)
            }
        };
    }
    match (made.kind.as_str(), &made.premises[..]) {
        ("assume", _) => format!("Caffeine supposed {}", made.formula),
        ("refl", _) => format!("Caffeine started from {}", made.formula),
        // The fact rewritten comes first, then the equation used on it.
        ("substitution", [input, equation]) => {
            format!("Caffeine replaced equals using {equation} in {input}")
        }
        (_, []) => format!("Caffeine worked out {}", made.formula),
        (_, premises) => {
            let from = premises.join(", ");
            format!("Caffeine worked out {} from {from}", made.formula)
        }
    }
}

/// A proposed line: the formula under the cup, and after it its reason,
/// under the flask when Z3 reported the rule and arguments. A line Z3
/// reported nothing for has the cup alone.
fn line(at: usize, line: &Written, cx: &App) -> Div {
    let mono = cx.theme().mono_font_family.clone();
    // A line that supposes something has the flag of a supposition.
    let supposed = (line.constructed.as_ref()).is_some_and(|made| made.kind == "assume");
    let by = match supposed {
        true => Kind::Supposition,
        false => Kind::ByCaffeine,
    };
    let cup = icons::named(("made", at), by, constructed(line));
    let row = div().flex().gap_x_2().child(cup);
    let text = |text: &str| div().font_family(mono.clone()).child(text.to_owned());
    // The formula and the reason are each as the reply gives them; a line
    // it gives neither for is shown whole.
    let formula = line.constructed.as_ref().map(|made| made.formula.as_str());
    let (Some(formula), Some(reason)) = (formula, line.reason.as_deref()) else {
        return row.child(text(&line.text));
    };
    let flask = observed(line).map(|seen| icons::named(("seen", at), Kind::BySolver, seen));
    row.child(text(formula)).children(flask).child(text(reason))
}

/// What the page is after and what Z3 said of it.
fn heading(case: &Case, proof: String, cx: &App) -> Div {
    let goal = match &case.goal {
        Some(goal) => format!("{proof} · goal {goal}"),
        None => proof,
    };
    let asked = (!case.solver.is_empty()).then(|| {
        (div().flex().gap_x_2())
            .child(icons::icon("by", Kind::BySolver))
            .child(case.solver.clone())
    });
    (div().flex().gap_x_2())
        .child(icons::icon("kind", Kind::Goal))
        .child(
            (div().flex().flex_wrap().gap_x_2().min_w_0().flex_1())
                .child(goal)
                .children(asked)
                .children(cases::raw_answer(case).map(|(raw, _)| cases::raw(raw, cx))),
        )
}

impl SuggestionsEditor {
    /// The action that inserts the lines, when Steps has checked the text
    /// with them and the reply is for the text as it stands; otherwise
    /// why there is nothing to insert, in the checker's own words.
    fn step_outcome(&self, reply: &Suggestion, stale: bool, cx: &mut Context<Self>) -> Div {
        let theme = cx.theme();
        let row = div().flex().flex_wrap().items_center().gap_2();
        if reply.edit.is_none() {
            let said = reply.diagnostic.as_ref().map(|diagnostic| {
                let at = format!("line {}, column {}", diagnostic.line, diagnostic.column);
                format!(
                    "Nothing to propose. Steps says at {at}: {}",
                    diagnostic.message
                )
            });
            let none = said.unwrap_or_else(|| "Nothing to propose.".to_owned());
            return row.text_color(theme.muted_foreground).child(none);
        }
        let row = row.child(
            div()
                .text_color(theme.success)
                .child("Steps checked the text with these lines."),
        );
        if stale {
            return row;
        }
        let insert = cx.listener(|this, _, _, cx| {
            this.document
                .update(cx, |document, cx| document.accept_edit(cx));
        });
        row.child(
            Button::new("insert")
                .xsmall()
                .primary()
                .label("Insert these lines")
                .on_click(insert),
        )
    }

    pub(super) fn stepped(&mut self, cx: &mut Context<Self>) -> AnyElement {
        let document = self.document.clone();
        let document = document.read(cx);
        let notes = cases::standing(document);
        let observed = document.observed();
        let stale = observed.as_ref().is_some_and(|observed| observed.stale);
        let reply = observed
            .map(|observed| observed.reply.clone())
            .filter(|reply| reply.error.is_none());
        let named = (reply.as_ref())
            .and_then(|reply| reply.cases.first())
            .map(|case| cases::proof(document, case))
            .unwrap_or_default();
        let body = reply.map(|reply| {
            let theme = cx.theme();
            let lines = reply.lines.iter().enumerate();
            let lines: Vec<Div> = lines.map(|(at, written)| line(at, written, cx)).collect();
            let none = (lines.is_empty() && reply.edit.is_some()).then(|| {
                let only = "No line is missing but the close.";
                div().text_color(theme.muted_foreground).child(only)
            });
            (div().flex().flex_col().gap_1().px_2().py_1())
                .when(stale, |body| body.opacity(0.5))
                .children(
                    reply
                        .cases
                        .first()
                        .map(|case| heading(case, named.clone(), cx)),
                )
                .child(div().flex().flex_col().pl_2().children(lines))
                .children(none)
                .child(self.step_outcome(&reply, stale, cx))
                .children(reply.cases.first().map(|case| super::leftovers(case, cx)))
        });
        let waiting = (body.is_none() && notes.is_empty())
            .then(|| vec![("Nothing has been asked.".to_owned(), Tone::Muted)]);
        div()
            .id("suggestions")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .child(cases::block(waiting.unwrap_or(notes), cx))
            .children(body)
            .into_any_element()
    }
}
