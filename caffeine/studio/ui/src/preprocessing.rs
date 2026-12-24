//! The preprocessing editor: one case's assertions as Z3 held them at one
//! stage, with what changed there and what Z3 reported. A read-only view
//! onto the solver's reply; two of them side by side compare two stages.

mod lists;

use std::rc::Rc;

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::{Value, json};

use crate::{
    cases::{self, Choice, Notes, Tone},
    controls,
    document::{Document, Watch},
    editor::{Control, Editor, EditorCtx},
    readout::Readout,
    suggestion::{Case, Snapshot},
};

pub struct PreprocessingEditor {
    document: Entity<Document>,
    readout: Entity<Readout>,
    /// The view's own focus: the readout is not always drawn.
    focus: FocusHandle,
    choice: Choice,
    /// The stage's name in the reply; the first stage when it has no such stage.
    stage: String,
    /// The rows under the text, rebuilt only when the reply or a choice
    /// changes them, so scrolling survives everything else.
    rows: Rc<Vec<lists::Row>>,
    headings: String,
    list: ListState,
    changed: Rc<dyn Fn(&mut App)>,
    _watch: Watch,
    _changes: Subscription,
}

impl Editor for PreprocessingEditor {
    const KIND: &'static str = "preprocessing";
    const LABEL: &'static str = "Preprocessing";

    fn build(ctx: &EditorCtx, saved: &Value, window: &mut Window, cx: &mut Context<Self>) -> Self {
        let checker = ctx.checker.clone();
        let mut this = Self {
            document: ctx.document.clone(),
            readout: cx.new(|cx| Readout::new(checker, None, window, cx)),
            focus: cx.focus_handle(),
            choice: Choice::restore(&saved["case"]),
            stage: saved["stage"].as_str().unwrap_or_default().to_owned(),
            rows: Rc::default(),
            headings: String::new(),
            list: lists::state(0),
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
        let case = self.choice.pick(&cases);
        let stages = case.map(|case| &case.snapshots[..]).unwrap_or_default();
        let names: Vec<&str> = stages.iter().map(|stage| stage.name.as_str()).collect();
        let at = names
            .iter()
            .position(|name| *name == self.stage)
            .unwrap_or(0);
        let mut all = vec![controls::picker(&cases, case, Self::pick, cx)];
        if !names.is_empty() {
            all.push(controls::switch("Stage", &names, at, Self::set_stage, cx));
        }
        all
    }

    fn save(&self, _: &App) -> Value {
        json!({ "case": self.choice.save(), "stage": self.stage })
    }
}

impl PreprocessingEditor {
    fn pick(&mut self, choice: Choice, window: &mut Window, cx: &mut Context<Self>) {
        self.choice.choose(choice);
        self.chose(window, cx);
    }

    fn set_stage(&mut self, stage: usize, window: &mut Window, cx: &mut Context<Self>) {
        let name = {
            let observed = self.document.read(cx).observed();
            let case = observed.and_then(|observed| self.choice.pick(&observed.reply.cases));
            case.and_then(|case| case.snapshots.get(stage))
                .map(|stage| stage.name.clone())
        };
        self.stage = name.unwrap_or_default();
        self.chose(window, cx);
    }

    /// The view's own state changed: show it and have the layout saved.
    fn chose(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.refresh(window, cx);
        (self.changed)(cx);
    }

    fn stage<'a>(&self, case: &'a Case) -> Option<&'a Snapshot> {
        let named = case.snapshots.iter().find(|stage| stage.name == self.stage);
        named.or_else(|| case.snapshots.first())
    }

    /// The stage's text, and whether it is in fact the reason there is none.
    fn text<'a>(&self, stage: &'a Snapshot) -> (&'a str, bool) {
        (&stage.ordered, stage.ordered_error.is_some())
    }

    /// Put the text of the shown stage into the readout.
    fn refresh(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.choice.heed(self.document.read(cx));
        let (text, source, headings, rows) = {
            let observed = self.document.read(cx).observed();
            let case = observed.and_then(|observed| self.choice.pick(&observed.reply.cases));
            let stage = case.and_then(|case| Some((case, self.stage(case)?)));
            let text = stage.map(|(_, stage)| self.text(stage).0.to_owned());
            // A typed observation is not source: it is shown as plain text.
            let source = stage.is_none_or(|(_, stage)| stage.copyable != Some(false));
            let (headings, rows) = stage.map(|(case, stage)| lists::rows(case, stage)).unzip();
            let rows = rows.unwrap_or_default();
            (text.unwrap_or_default(), source, headings, rows)
        };
        if rows != *self.rows {
            self.list = lists::state(rows.len());
            self.rows = Rc::new(rows);
        }
        self.headings = headings.unwrap_or_default();
        self.readout
            .update(cx, |readout, cx| readout.show(&text, source, window, cx));
        cx.notify();
    }

    /// What the reply says about this case's run, above the text.
    fn facts(&self, case: &Case, notes: &mut Notes) {
        let said = match (case.snapshots.is_empty(), case.checked) {
            (false, _) => case.solver.clone(),
            (true, true) => "no stages: this case is checked and Z3 was not asked".to_owned(),
            (true, false) => "no stages: Z3 was not asked".to_owned(),
        };
        notes.push((format!("{} · {said}", cases::label(case)), Tone::Plain));
        notes.extend(cases::raw_answer(case));
        if case.snapshots.is_empty() {
            notes.extend(case.notes.iter().map(|note| (note.clone(), Tone::Muted)));
        }
        // A stage with no text at all says why in the text's place.
        let typed = |stage: &Snapshot| stage.copyable == Some(false) && !self.text(stage).1;
        if self.stage(case).is_some_and(typed) {
            let typed = "Typed observation: for reading only, not source the language can take.";
            notes.push((typed.to_owned(), Tone::Warning));
        }
    }
}

impl Focusable for PreprocessingEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

impl Render for PreprocessingEditor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        // Under Steps the only call to Z3 is the finder's. Its stages are
        // shown as any call's are, when its reply has them.
        let document = self.document.read(cx);
        let staged = document.observed().is_some_and(|observed| {
            let cases = observed.reply.cases.iter();
            cases.clone().any(|case| !case.snapshots.is_empty())
        });
        if document.steps() && !staged {
            return cases::no_stages(&self.focus, document, cx);
        }
        self.usual(window, cx).into_any_element()
    }
}

impl PreprocessingEditor {
    /// The view while the default checker is the one chosen.
    fn usual(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let document = self.document.read(cx);
        let observed = document.observed();
        let case = (observed.as_ref()).and_then(|observed| self.choice.pick(&observed.reply.cases));
        let stage = case.and_then(|case| self.stage(case));
        let mut notes = cases::standing(document);
        if let Some(case) = case {
            self.facts(case, &mut notes);
        }
        let stale = observed.is_some_and(|observed| observed.stale);
        let body = div()
            .flex_1()
            .min_h(cases::BODY)
            .overflow_hidden()
            .when(stale, |body| body.opacity(0.5));
        let body = match stage.map(|stage| self.text(stage)) {
            Some((reason, true)) => {
                let warning = cx.theme().warning;
                body.p_2()
                    .text_sm()
                    .text_color(warning)
                    .child(reason.to_owned())
            }
            Some((_, false)) => body.child(self.readout.clone()),
            None => body,
        };
        let lists = stage.map(|_| lists::region(&self.headings, &self.list, &self.rows, cx));
        div()
            .track_focus(&self.focus)
            .size_full()
            .overflow_hidden()
            .flex()
            .flex_col()
            .child(cases::block(notes, cx))
            .child(body)
            .children(lists)
    }
}
