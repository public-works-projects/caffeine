//! What the views of the solver's cases share: which case a view shows, and
//! the lines that say where the data stands. Each view keeps its own choice.

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::{Value, json};

use crate::{
    document::{CheckState, Discovery, Document},
    focus::Focus,
    reply::headline,
    suggestion::{Case, Suggestion},
};

/// Said over the inspection example wherever its reply is shown.
const INSPECTION: &str = "Inspection example, read-only: this is the language's own solver query, \
                          not the Source text. It stays until the text is next put to Z3.";

/// The case a view was last told to show: by the focus, or by the user,
/// whose choice holds until the focus moves to another proof or arm. Empty
/// until either has spoken.
#[derive(Clone, Default)]
pub struct Choice {
    theorem: String,
    /// Empty for a whole proof: any of its cases will do.
    name: String,
    /// The statement check chosen, when the user chose a page; the focus
    /// chooses an arm and takes its first page that is not checked.
    check: Option<Option<usize>>,
    /// The focus this choice last gave way to.
    followed: Option<Focus>,
    /// The last of the document's own choices this one took.
    heeded: u64,
}

impl Choice {
    pub fn of(case: &Case) -> Self {
        Self {
            theorem: case.theorem.clone(),
            name: case.name.clone(),
            check: Some(case.check_index),
            followed: None,
            heeded: 0,
        }
    }

    pub fn restore(saved: &Value) -> Self {
        let text = |key: &str| saved[key].as_str().unwrap_or_default().to_owned();
        Self {
            theorem: text("theorem"),
            name: text("name"),
            check: None,
            followed: None,
            heeded: 0,
        }
    }

    pub fn save(&self) -> Value {
        json!({ "theorem": self.theorem, "name": self.name })
    }

    /// Give way to the focus when it has moved to another proof or arm.
    pub fn follow(&mut self, focus: Option<&Focus>) {
        let Some(focus) = focus else {
            return;
        };
        let moved = (self.followed.as_ref()).is_none_or(|before| !before.same_place(focus));
        if moved {
            self.theorem = focus.spec.clone();
            self.name = focus.case().unwrap_or_default().to_owned();
            self.check = None;
        }
        self.followed = Some(focus.clone());
    }

    /// Give way to the focus, then to a page chosen for every view since
    /// this one last looked.
    pub fn heed(&mut self, document: &Document) {
        self.follow(document.focus());
        let (asked, chosen) = document.chosen();
        if asked != self.heeded {
            self.heeded = asked;
            if let Some(chosen) = chosen {
                self.choose(chosen.clone());
            }
        }
    }

    /// Whether this is the choice of exactly the page `case`.
    pub fn is(&self, case: &Case) -> bool {
        (self.theorem == case.theorem && self.name == case.name)
            && self.check == Some(case.check_index)
    }

    /// Take the user's choice, which holds until the focus next moves.
    pub fn choose(&mut self, choice: Self) {
        (self.theorem, self.name, self.check) = (choice.theorem, choice.name, choice.check);
    }

    /// The chosen page if the reply still has it; or of the chosen arm, or
    /// for a whole proof of any of its arms, the first page that is not
    /// checked; otherwise the first page that is not checked, or failing
    /// that the first page.
    pub fn pick<'a>(&self, cases: &'a [Case]) -> Option<&'a Case> {
        let arm = |case: &&Case| case.theorem == self.theorem && case.name == self.name;
        let chosen = |case: &&Case| arm(case) && self.check == Some(case.check_index);
        let within =
            |case: &&Case| case.theorem == self.theorem && (self.name.is_empty() || arm(case));
        (cases.iter().find(chosen))
            .or_else(|| cases.iter().find(|case| within(case) && !case.checked))
            .or_else(|| cases.iter().find(within))
            .or_else(|| cases.iter().find(|case| !case.checked))
            .or_else(|| cases.first())
    }
}

/// The focus as a header says it, for the views that follow it. Under
/// Steps it is the proof the cursor is in.
pub fn subject(document: &Document) -> Option<SharedString> {
    if document.steps() {
        let scope = document.stepped()?.reply.scope.as_ref()?;
        return Some(scope.spec.clone().into());
    }
    document.focus().map(|focus| focus.label().into())
}

/// The preprocessing view while Steps is the checker and there are no
/// stages to show. The checker asks nothing of Z3; the finder of missing
/// lines asks it once, and its reply has no stages of that call.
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

/// Said in the view of the default checker's search for measures.
pub const NO_MEASURES: &str = "Steps does not search for measures.";

/// A view that has nothing to show while Steps is the checker: it says so,
/// and shows nothing the other checker left.
pub fn beside_steps(focus: &FocusHandle, why: &str, cx: &App) -> AnyElement {
    let rest = "Steps is the checker chosen for this text, and this view shows what the \
                Default checker works out. Choose Default in the strip at the top to see it.";
    let notes = vec![
        (why.to_owned(), Tone::Plain),
        (rest.to_owned(), Tone::Muted),
    ];
    div()
        .id("beside-steps")
        .track_focus(focus)
        .size_full()
        .text_xs()
        .child(block(notes, cx))
        .into_any_element()
}

/// A bar beside what belongs to the focus; what does not is dimmed. With no
/// focus nothing is marked.
pub fn marked(block: Div, focus: Option<bool>, cx: &App) -> Div {
    let theme = cx.theme();
    let bar = match focus {
        Some(true) => theme.primary,
        _ => theme.transparent,
    };
    (block.border_l_2().border_color(bar).pl_1())
        .when(focus == Some(false), |block| block.opacity(0.55))
}

/// The page's proof and arm, and for a statement check which one it is,
/// counted from one as the lines of the text are.
pub fn label(case: &Case) -> String {
    let statement = case
        .check_index
        .map(|index| format!(" · statement {}", index + 1));
    format!(
        "{} / {}{}",
        case.theorem,
        case.name,
        statement.unwrap_or_default()
    )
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

/// Where the solver's data stands for the current text: being asked for,
/// failed, missing, or left over from an older text.
pub fn standing(document: &Document) -> Notes {
    let mut notes = Notes::new();
    if document.steps() {
        return standing_steps(document, notes);
    }
    match (document.discovery(), document.state()) {
        (Discovery::Pending, _) => notes.push(("Asking Z3…".to_owned(), Tone::Muted)),
        (Discovery::Failed(message), _) => notes.push((format!("Z3: {message}"), Tone::Danger)),
        (Discovery::Answered(_), _) => {}
        (Discovery::Idle, CheckState::Pending) => notes.push(("Checking…".to_owned(), Tone::Muted)),
        (Discovery::Idle, CheckState::Failed(message)) => {
            notes.push((format!("Checker unavailable: {message}"), Tone::Danger));
        }
        (Discovery::Idle, CheckState::Answered(_)) => {
            notes.push(("Z3 has not been asked.".to_owned(), Tone::Muted));
        }
    }
    let Some(observed) = document.observed() else {
        notes.push(("No data.".to_owned(), Tone::Muted));
        return notes;
    };
    if observed.stale {
        notes.push(("stale: from an older text".to_owned(), Tone::Warning));
    }
    if document.inspection() {
        notes.push((INSPECTION.to_owned(), Tone::Warning));
    }
    if let Some(error) = &observed.reply.error {
        notes.extend(failure(&observed.reply, error));
    } else if observed.reply.cases.is_empty() {
        notes.push(("The reply has no cases.".to_owned(), Tone::Muted));
    }
    if observed.reply.solver_failed {
        let failed = "The solver failed and was discarded.";
        notes.push((failed.to_owned(), Tone::Danger));
    }
    notes
}

/// The same while Steps is the checker and its writer the one that asks Z3.
fn standing_steps(document: &Document, mut notes: Notes) -> Notes {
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
        let names = format!("Not offered to the search: {}", withheld.join(", "));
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

/// Why there is no session. When the reply places the fault in the
/// submitted text, that is said as the answer editor says it; otherwise
/// the session's own words are all there is.
fn failure(reply: &Suggestion, error: &str) -> Notes {
    match submitted(reply) {
        notes if notes.is_empty() => vec![(error.to_owned(), Tone::Danger)],
        notes => notes,
    }
}

/// What the checker makes of the text the reply is about, when that text
/// is not checked: its status and place, on one line. The message is the
/// answer editor's to give. It is about the text as submitted, not about a
/// proposal.
pub fn submitted(reply: &Suggestion) -> Notes {
    let Some(diagnostic) = &reply.diagnostic else {
        return Notes::new();
    };
    let headline = headline(reply.status.as_deref().unwrap_or_default());
    let at = format!("line {}, column {}", diagnostic.line, diagnostic.column);
    vec![(format!("Submitted text · {headline} · {at}"), Tone::Danger)]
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
