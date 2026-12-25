//! What the views of the Steps writer's one call to Z3 share: the lines
//! that say where its data stands.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use crate::{
    document::{Discovery, Document},
    suggestion::Case,
};

/// The proof the cursor is in, as a header says it.
pub fn subject(document: &Document) -> Option<SharedString> {
    let reply = document.stepped()?.reply;
    let scope = reply.scope.as_ref()?;
    let name = reply.proof_around(scope.span);
    Some(name.unwrap_or_else(|| scope.spec.clone()).into())
}

/// The proof the writer's reply is about, as a header says it: the one
/// its lines would go into, wherever the cursor is.
pub fn written_subject(document: &Document) -> Option<SharedString> {
    let case = document.observed()?.reply.cases.first()?;
    Some(proof(document, case).into())
}

/// The proof a page of the writer's reply is about, named by where the
/// page says it is: a spec may have several proofs.
pub fn proof(document: &Document, case: &Case) -> String {
    let stepped = document.stepped().filter(|stepped| !stepped.stale);
    let named = (stepped.zip(case.source_range))
        .and_then(|(stepped, within)| stepped.reply.proof_around(within));
    named.unwrap_or_else(|| case.theorem.clone())
}

/// What the preprocessing view says: the checker asks nothing of Z3; the
/// finder of missing lines asks it once, and its reply has no stages of
/// that call.
pub fn no_stages(focus: &FocusHandle, document: &Document, cx: &App) -> AnyElement {
    let asked = document.observed().filter(|observed| !observed.stale);
    let asked = asked.is_some_and(|observed| !observed.reply.cases.is_empty());
    let finder = match (document.discovery(), asked) {
        (Discovery::Pending, _) => "The finder of missing lines is asking Z3…",
        (_, true) => {
            "The finder of missing lines asked Z3 once for this proof. Its reply has no \
             preprocessing stages of that call, so there is none to show here: the Query \
             and Run views show what was asked and what Z3 did."
        }
        (_, false) => "The finder of missing lines has not asked Z3 for this proof.",
    };
    let notes = vec![
        ("The Steps checker does not use Z3.".to_owned(), Tone::Plain),
        (finder.to_owned(), Tone::Muted),
    ];
    div()
        .id("no-stages")
        .track_focus(focus)
        .size_full()
        .text_xs()
        .child(block(notes, cx))
        .into_any_element()
}

/// The page's proof and its name in the reply.
pub fn label(case: &Case) -> String {
    format!("{} / {}", case.theorem, case.name)
}

#[derive(Clone, Copy)]
pub enum Tone {
    Plain,
    Muted,
    Warning,
    Danger,
    /// Small, dim and monospace, set beside the note before it.
    Raw,
}

pub type Notes = Vec<(String, Tone)>;

/// Where the writer's data stands for the current text: being asked for,
/// failed, missing, or left over from an older text.
pub fn standing(document: &Document) -> Notes {
    let mut notes = Notes::new();
    let stepped = document.stepped().filter(|stepped| !stepped.stale);
    let status = stepped.as_ref().map(|stepped| stepped.reply.status());
    match (document.discovery(), status) {
        (Discovery::Pending, _) => notes.push(("Asking Z3…".to_owned(), Tone::Muted)),
        (Discovery::Failed(message), _) => notes.push((format!("Z3: {message}"), Tone::Danger)),
        (Discovery::Answered(_), _) => {}
        (Discovery::Idle, None) => notes.extend(crate::answer::steps_waiting(document)),
        (Discovery::Idle, Some(crate::steps::Status::Checked)) => {
            let checked = "Steps checked the text: no line is missing.";
            notes.push((checked.to_owned(), Tone::Muted));
        }
        (Discovery::Idle, Some(_)) => {
            // An `allow` that cannot stand is why nothing is looked for.
            let offer = stepped
                .as_ref()
                .and_then(|stepped| stepped.reply.offer_error.as_ref());
            if let Some(offer) = offer {
                notes.push((offer.message.clone(), Tone::Warning));
            }
            // The writer adds lines to a proof without blocks only.
            let scope = stepped
                .as_ref()
                .and_then(|stepped| stepped.reply.scope.as_ref());
            // The proof at the cursor is the unfinished one when what
            // Steps still wants is in it.
            let wanted = stepped
                .as_ref()
                .and_then(|stepped| stepped.reply.error.as_ref());
            let scope = scope.filter(|scope| {
                wanted.is_some_and(|wanted| {
                    scope.span.start <= wanted.span.start && wanted.span.end <= scope.span.end
                })
            });
            let tree = scope.and_then(|scope| scope.tree.as_ref());
            if tree.is_some_and(|tree| tree.has_arms()) {
                let blocks = "Lines are not proposed for a proof with if or cases blocks.";
                notes.push((blocks.to_owned(), Tone::Muted));
            }
            notes.push(("Z3 has not been asked.".to_owned(), Tone::Muted));
        }
    }
    let Some(observed) = document.observed() else {
        return notes;
    };
    if observed.stale {
        notes.push(("stale: from an older text".to_owned(), Tone::Warning));
    }
    // A search that stalls for want of rules it was not offered has not
    // failed: the rules are named, and what it says is given after.
    let withheld = observed.reply.cases.first();
    let withheld = withheld
        .map(|case| &case.not_offered[..])
        .unwrap_or_default();
    let stalled = observed.reply.edit.is_none() && !withheld.is_empty();
    if stalled {
        let names = withheld.join(", ");
        let names = format!(
            "Not offered to the search: {names}. To offer them, write in the proof: allow {names}"
        );
        notes.push((names, Tone::Plain));
    }
    if let Some(error) = &observed.reply.error {
        match stalled {
            true => notes.push((error.clone(), Tone::Muted)),
            false => {
                notes.push(("Steps writer".to_owned(), Tone::Danger));
                notes.push((error.clone(), Tone::Plain));
            }
        }
    }
    if observed.reply.solver_failed {
        let failed = "The solver failed and was discarded.";
        notes.push((failed.to_owned(), Tone::Danger));
    }
    notes
}

/// Z3's own answer for the case, with its reason when it could not decide,
/// to set beside the verdict sentence.
pub fn raw_answer(case: &Case) -> Option<(String, Tone)> {
    let result = case.solver_result.as_ref()?;
    let raw = match &result.reason_unknown {
        Some(reason) => format!("{} ({reason})", result.answer),
        None => result.answer.clone(),
    };
    Some((raw, Tone::Raw))
}

/// Raw text as it is set beside a sentence.
pub fn raw(text: String, cx: &App) -> Div {
    let theme = cx.theme();
    div()
        .font_family(theme.mono_font_family.clone())
        .text_color(theme.muted_foreground)
        .opacity(0.8)
        .child(text)
}

/// The least height of the text under the notes: in a short area the lists
/// below it give way first, and the text is never squeezed to nothing.
pub const BODY: Pixels = px(60.);

/// A tight block of notes, one per line.

pub fn block(notes: Notes, cx: &App) -> Div {
    let theme = cx.theme();
    let mut lines: Vec<Div> = Vec::new();
    for (text, tone) in notes {
        let color = match tone {
            Tone::Plain => theme.foreground,
            Tone::Muted => theme.muted_foreground,
            Tone::Warning => theme.warning,
            Tone::Danger => theme.danger,
            Tone::Raw => {
                let before = lines.pop().unwrap_or_else(div);
                lines.push(before.child(raw(text, cx)));
                continue;
            }
        };
        lines.push(
            div()
                .flex()
                .flex_wrap()
                .gap_x_2()
                .text_color(color)
                .child(div().min_w_0().max_w_full().child(text)),
        );
    }
    div()
        .flex()
        .flex_col()
        .flex_none()
        .px_2()
        .py_1()
        .text_xs()
        .border_b_1()
        .border_color(theme.border)
        .children(lines)
}
