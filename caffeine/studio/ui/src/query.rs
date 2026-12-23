//! The query editor: what Z3 is sent for one case, as Caffeine text or as the
//! SMT-LIB script itself. A read-only view onto the solver's reply.

use std::rc::Rc;

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::{Value, json};

use crate::{
    cases::{self, Choice, Notes, Tone},
    controls,
    document::{Document, Watch},
    editor::{Control, Editor, EditorCtx},
    readout::Readout,
    suggestion::Case,
};

const FORMS: [&str; 2] = ["Caffeine", "SMT-LIB"];

/// Said in place of the Caffeine form of the inspection example's query.
const INEXPRESSIBLE: &str = "Not expressible in Caffeine source yet. The SMT-LIB form shows \
                             the query as the solver was given it.";

pub struct QueryEditor {
    document: Entity<Document>,
    readout: Entity<Readout>,
    /// The view's own focus: the readout is not always drawn.
    focus: FocusHandle,
    choice: Choice,
    /// Show the SMT-LIB script rather than its Caffeine rendering.
    smt: bool,
    changed: Rc<dyn Fn(&mut App)>,
    _watch: Watch,
    _changes: Subscription,
}

impl Editor for QueryEditor {
    const KIND: &'static str = "query";
    const LABEL: &'static str = "Query";

    fn build(ctx: &EditorCtx, saved: &Value, window: &mut Window, cx: &mut Context<Self>) -> Self {
        let checker = ctx.checker.clone();
        let mut this = Self {
            document: ctx.document.clone(),
            readout: cx.new(|cx| Readout::new(checker, window, cx)),
            focus: cx.focus_handle(),
            choice: Choice::restore(&saved["case"]),
            smt: saved["form"].as_str() == Some("smt"),
            changed: ctx.changed.clone(),
            _watch: ctx.document.update(cx, |document, cx| document.watch(cx)),
            _changes: cx.observe_in(&ctx.document, window, |this, _, window, cx| {
                this.refresh(window, cx)
            }),
        };
        this.refresh(window, cx);
        this
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).title()
    }

    fn subject(&self, cx: &App) -> Option<SharedString> {
        cases::subject(self.document.read(cx))
    }

    fn controls(&mut self, _: &mut Window, cx: &mut Context<Self>) -> Vec<Control> {
        let document = self.document.read(cx);
        let cases = document
            .observed()
            .map(|observed| &observed.reply.cases[..]);
        let cases = cases.unwrap_or_default().to_vec();
        let picker = controls::picker(&cases, self.choice.pick(&cases), Self::pick, cx);
        let form = controls::switch("Form", &FORMS, self.smt as usize, Self::set_form, cx);
        vec![picker, form]
    }

    fn save(&self, _: &App) -> Value {
        let form = if self.smt { "smt" } else { "caffeine" };
        json!({ "case": self.choice.save(), "form": form })
    }
}

impl QueryEditor {
    fn pick(&mut self, choice: Choice, window: &mut Window, cx: &mut Context<Self>) {
        self.choice.choose(choice);
        self.chose(window, cx);
    }

    fn set_form(&mut self, form: usize, window: &mut Window, cx: &mut Context<Self>) {
        self.smt = form == 1;
        self.chose(window, cx);
    }

    /// The view's own state changed: show it and have the layout saved.
    fn chose(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.refresh(window, cx);
        (self.changed)(cx);
    }

    /// Put the text of the shown case, in the shown form, into the readout.
    fn refresh(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.choice.heed(self.document.read(cx));
        let text = {
            let observed = self.document.read(cx).observed();
            let case = observed.and_then(|observed| self.choice.pick(&observed.reply.cases));
            case.map(|case| self.text(case).to_owned())
                .unwrap_or_default()
        };
        // A query with no Caffeine form, as the Steps writer's, is shown
        // as the script Z3 was given.
        let highlighted = !self.smt && !text.starts_with(';');
        self.readout.update(cx, |readout, cx| {
            readout.show(&text, highlighted, window, cx)
        });
        cx.notify();
    }

    fn text<'a>(&self, case: &'a Case) -> &'a str {
        if self.smt || case.query.is_empty() {
            &case.smt
        } else {
            &case.query
        }
    }

    /// One line of counts, then what the reply says about this query.
    fn facts(&self, case: &Case, notes: &mut Notes) {
        let sent = match (case.solver.is_empty(), case.checked) {
            (false, _) => case.solver.clone(),
            (true, true) => "not sent to Z3: this case is checked".to_owned(),
            (true, false) => "not sent to Z3".to_owned(),
        };
        let counts = format!(
            "{} · lines {} · assertions {} · {sent}",
            cases::label(case),
            self.text(case).lines().count(),
            case.origins.len(),
        );
        notes.push((counts, Tone::Plain));
        notes.extend(cases::raw_answer(case));
        notes.extend(
            case.warnings
                .iter()
                .map(|warning| (warning.clone(), Tone::Warning)),
        );
        if case.solver.is_empty() {
            notes.extend(case.notes.iter().map(|note| (note.clone(), Tone::Muted)));
        }
    }
}

/// Why each assertion and each declaration is in the query, as the reply
/// gives it. Both lists are numbered in the order of the text.
fn reasons(case: &Case, pointed: Option<usize>, cx: &App) -> Stateful<Div> {
    let theme = cx.theme();
    let list = |heading: String, reasons: &[String], pointed: Option<usize>| {
        let rows = reasons.iter().enumerate().map(|(at, reason)| {
            (div().flex().gap_x_2())
                .when(pointed == Some(at), |row| row.bg(theme.selection))
                .child(cases::raw(format!("{:>3}", at + 1), cx))
                .child(reason.clone())
        });
        (div().flex().flex_col())
            .child(div().text_color(theme.muted_foreground).child(heading))
            .children(rows)
    };
    let assertions = format!("Why each assertion is there ({})", case.origins.len());
    let declarations = format!(
        "Why each declaration is there ({})",
        case.declaration_origins.len()
    );
    div()
        .id("reasons")
        .min_h_0()
        .max_h(px(170.))
        .overflow_y_scroll()
        .flex()
        .flex_col()
        .gap_1()
        .px_2()
        .py_1()
        .text_xs()
        .border_t_1()
        .border_color(theme.border)
        .child(list(assertions, &case.origins, pointed))
        .child(list(declarations, &case.declaration_origins, None))
}

impl Focusable for QueryEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

impl Render for QueryEditor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        self.usual(window, cx).into_any_element()
    }
}

impl QueryEditor {
    /// The view while the default checker is the one chosen.
    fn usual(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let document = self.document.read(cx);
        let observed = document.observed();
        let case = (observed.as_ref()).and_then(|observed| self.choice.pick(&observed.reply.cases));
        let mut notes = cases::standing(document);
        if let Some(case) = case {
            self.facts(case, &mut notes);
        }
        // The inspection example is a solver query with no Caffeine form.
        let inspection = (observed.as_ref())
            .is_some_and(|observed| observed.reply.status.as_deref() == Some("inspection"));
        let stale = observed.is_some_and(|observed| observed.stale);
        let body = div()
            .flex_1()
            .min_h(cases::BODY)
            .overflow_hidden()
            .when(stale, |body| body.opacity(0.5));
        let body = match (case.is_some(), inspection && !self.smt) {
            (false, _) => body,
            (true, false) => body.child(self.readout.clone()),
            (true, true) => {
                let warning = cx.theme().warning;
                body.p_2()
                    .text_sm()
                    .text_color(warning)
                    .child(INEXPRESSIBLE)
            }
        };
        div()
            .track_focus(&self.focus)
            .size_full()
            .overflow_hidden()
            .flex()
            .flex_col()
            .child(cases::block(notes, cx))
            .child(body)
            .children(case.map(|case| {
                reasons(case, document.assertion(), cx).when(stale, |list| list.opacity(0.5))
            }))
    }
}
