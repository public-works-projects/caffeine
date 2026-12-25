//! The answer: Steps' verdict on the whole text, the proofs it completed
//! and what they assume.

use gpui_kit::{
    component::{ActiveTheme, Sizable, button::Button, scroll::ScrollableElement},
    prelude::*,
    *,
};

use super::{AnswerEditor, rest, row};
use crate::{
    cases::{self, Notes, Tone},
    document::Document,
    icons::{self, Kind},
    reply::Form,
    steps::{Reply, Status},
};

/// The one-based line and column of a byte offset, as headlines say them.
fn place(source: &str, offset: usize) -> (usize, usize) {
    let before = source.get(..offset).unwrap_or(source);
    let line = before.matches('\n').count() + 1;
    let column = before
        .rsplit('\n')
        .next()
        .unwrap_or_default()
        .chars()
        .count()
        + 1;
    (line, column)
}

/// Where Steps stands when it has no answer for the text as it is.
pub fn waiting(document: &Document) -> Option<(String, Tone)> {
    match document.stepping()? {
        Ok(()) => Some(("Checking with Steps…".to_owned(), Tone::Muted)),
        Err(message) => Some((
            format!("Steps has not checked this text: {message}."),
            Tone::Danger,
        )),
    }
}

/// The headline: who says it, what, and where the diagnostic is.
fn headline(reply: &Reply, source: Option<&str>) -> String {
    let status = reply.status();
    let mut line = match status {
        // These two headlines name the checker themselves.
        Status::Unsupported => status.headline().to_owned(),
        Status::Unknown => format!("{}: {}", status.headline(), reply.status),
        _ => format!("Steps · {}", status.headline()),
    };
    match (&reply.error, source) {
        (Some(error), Some(source)) => {
            let (line_number, column) = place(source, error.span.start);
            line.push_str(&format!(" · line {line_number}, column {column}"));
        }
        (Some(_), None) => {}
        (None, _) => {
            let proofs = match reply.specs.len() {
                1 => "1 proof".to_owned(),
                count => format!("{count} proofs"),
            };
            line.push_str(&format!(" · {proofs}"));
            // Said here, where a small pane shows it too.
            if status == Status::Checked && !reply.specs.is_empty() && reply.postulates.is_empty() {
                line.push_str(" · nothing is assumed");
            }
        }
    }
    line
}

/// What the whole text assumes, by how each postulate was written.
fn totals(reply: &Reply) -> Vec<(Form, String)> {
    let assumed = reply.by_form(&reply.postulates).into_iter();
    assumed
        .map(|(form, names)| {
            let line = format!("{}, {}): {}", form.words().0, names.len(), names.join(", "));
            (form, line)
        })
        .collect()
}

impl AnswerEditor {
    pub(super) fn stepped(&mut self, cx: &mut Context<Self>) -> AnyElement {
        let document = self.document.read(cx);
        let theme = cx.theme();
        let (mono, dim) = (theme.mono_font_family.clone(), theme.muted_foreground);
        let mut notes: Notes = waiting(document).into_iter().collect();
        let stepped = document.stepped();
        let stale = stepped.as_ref().is_some_and(|stepped| stepped.stale);
        if stale {
            notes.push(("stale: from an older text".to_owned(), Tone::Warning));
        }
        // A checker that failed to answer is asked again by any edit, and
        // by this.
        let again = matches!(document.stepping(), Some(Err(_))).then(|| {
            let again = cx.listener(|this, _, _, cx| {
                this.document
                    .update(cx, |document, cx| document.step_again(cx));
            });
            let button = Button::new("step-again").xsmall().label("Try again");
            div().flex().px_2().pb_1().child(button.on_click(again))
        });
        let mut after = Notes::new();
        let verdict = stepped.as_ref().map(|stepped| {
            let reply = stepped.reply;
            let (kind, color) = match reply.status() {
                Status::Checked => (Kind::Checked, theme.success),
                Status::Open => (Kind::Open, theme.danger),
                Status::Invalid => (Kind::Rejected, theme.danger),
                // Not a verdict on the text: no verdict's icon or colour.
                Status::Unsupported | Status::Unknown => (Kind::Unknown, theme.warning),
            };
            let source = (!stale).then(|| document.source().as_ref());
            let line = headline(reply, source);
            after.extend((reply.error.iter()).map(|error| (error.message.clone(), Tone::Plain)));
            let icon = match kind {
                Kind::Unknown => icons::named("kind", kind, "no verdict".to_owned()),
                kind => icons::icon("kind", kind),
            };
            let headline = (div().id(("verdict", 0usize)).flex().flex_wrap().gap_x_2())
                .child(icon)
                .px_2()
                .pt_1()
                .text_color(color)
                .child(line);
            // The headline leads to where the diagnostic is.
            let at = reply.error.as_ref().filter(|_| !stale);
            match at.map(|error| error.span.start) {
                Some(offset) => {
                    headline
                        .cursor_pointer()
                        .on_click(cx.listener(move |this, _, _, cx| {
                            this.document
                                .update(cx, |document, cx| document.go_to_offset(offset, cx));
                        }))
                }
                None => headline,
            }
        });
        let reply = stepped.as_ref().map(|stepped| stepped.reply);
        let specs = reply
            .iter()
            .flat_map(|reply| reply.proved().into_iter().map(move |proof| (*reply, proof)));
        let specs = specs.enumerate().map(|(at, (reply, (name, proof, spec)))| {
            // A statement longer than the row is wide goes on over lines.
            let statement = div()
                .min_w_0()
                .max_w_full()
                .font_family(mono.clone())
                .child(spec.statement.clone());
            let rests = reply.by_form(&spec.postulates).into_iter().enumerate();
            let rests = rests.map(|(at, (form, names))| {
                let part = format!("{} {}", form.words().1, names.join(", "));
                (rest(("rests", at), Kind::Postulate, Some(form)).text_color(dim)).child(part)
            });
            // The row leads to the proof, which is one of several a spec
            // may have.
            let place = proof.filter(|_| !stale);
            let heading = row(("spec", at), Kind::Proved);
            let heading = match place.map(|span| span.start) {
                Some(offset) => {
                    heading
                        .cursor_pointer()
                        .on_click(cx.listener(move |this, _, _, cx| {
                            this.document
                                .update(cx, |document, cx| document.go_to_offset(offset, cx));
                        }))
                }
                None => heading,
            };
            // Every spec the reply lists has a proof Steps completed.
            heading
                .child(format!("spec {}", spec.heading_as(&name)))
                .child(statement)
                .children(rests)
        });
        let specs: Vec<_> = specs.collect();
        // A proof that is finished but for what it waits for.
        let waiting = reply.iter().flat_map(|reply| &reply.proofs);
        let waiting = waiting.filter(|proof| !proof.waits.is_empty());
        let waiting = waiting.enumerate().map(|(at, proof)| {
            let start = proof.span.start;
            let row = row(("waits", at), Kind::Open);
            let row = match stale {
                true => row,
                false => row
                    .cursor_pointer()
                    .on_click(cx.listener(move |this, _, _, cx| {
                        this.document
                            .update(cx, |document, cx| document.go_to_offset(start, cx));
                    })),
            };
            row.child(format!("proof {}", proof.spec)).child(
                div().min_w_0().max_w_full().text_color(dim).child(format!(
                    "all its lines hold; waits for {}",
                    proof.waits.join(", ")
                )),
            )
        });
        let waiting: Vec<_> = waiting.collect();
        let totals = reply.iter().flat_map(|reply| totals(reply));
        let totals = totals
            .enumerate()
            .map(|(at, (form, line))| rest(("total", at), Kind::Postulate, Some(form)).child(line));
        let totals: Vec<_> = totals.collect();
        let defined = reply.filter(|reply| !reply.definitions.is_empty());
        let defined = defined.map(|reply| {
            let names = reply.definitions.join(", ");
            div()
                .min_w_0()
                .max_w_full()
                .child(format!("Definitions checked: {names}"))
        });
        div()
            .id("answer")
            .track_focus(&self.focus)
            .size_full()
            .text_xs()
            .when(stale, |pane| pane.opacity(0.5))
            .when(!notes.is_empty(), |pane| {
                pane.child(cases::block(notes, cx).border_b_0())
            })
            .children(again)
            .children(verdict)
            .when(!after.is_empty(), |pane| {
                pane.child(cases::block(after, cx).border_b_0())
            })
            .child(
                div()
                    .flex()
                    .flex_col()
                    .px_2()
                    .children(specs)
                    .children(waiting),
            )
            .child(
                div()
                    .flex()
                    .flex_col()
                    .px_2()
                    .py_1()
                    .children(defined)
                    .children(totals),
            )
            .overflow_y_scrollbar()
            .into_any_element()
    }
}
