//! The preprocessing editor: one case's assertions as Z3 held them at one
//! stage, with what changed there and what Z3 reported. A read-only view
//! onto the solver's reply; two of them side by side compare two stages.

use std::rc::Rc;

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::{Value, json};

use crate::{
    cases::{self, Choice, Notes, Tone},
    controls,
    document::{Document, Watch},
    editor::{Editor, EditorCtx},
    readout::Readout,
    suggestion::{Case, Snapshot},
};

/// The first is the default. The compact one stays reachable, never chosen for the user.
const RENDERINGS: [&str; 2] = ["Ordered", "Compact"];

pub struct PreprocessingEditor {
    document: Entity<Document>,
    readout: Entity<Readout>,
    choice: Choice,
    /// The stage's name in the reply; the first stage when it has no such stage.
    stage: String,
    compact: bool,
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
            readout: cx.new(|cx| Readout::new(checker, window, cx)),
            choice: Choice::restore(&saved["case"]),
            stage: saved["stage"].as_str().unwrap_or_default().to_owned(),
            compact: saved["rendering"].as_str() == Some("compact"),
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
        self.document.read(cx).name().clone()
    }

    fn header(&mut self, _: &mut Window, cx: &mut Context<Self>) -> Option<AnyElement> {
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
        let mut header = controls::row().child(controls::picker(&cases, case, Self::pick, cx));
        if !names.is_empty() {
            let rendering = self.compact as usize;
            header = header
                .child(controls::switch("stage", &names, at, Self::set_stage, cx))
                .child(controls::switch(
                    "rendering",
                    &RENDERINGS,
                    rendering,
                    Self::set_rendering,
                    cx,
                ));
        }
        Some(header.into_any_element())
    }

    fn save(&self, _: &App) -> Value {
        let rendering = if self.compact { "compact" } else { "ordered" };
        json!({ "case": self.choice.save(), "stage": self.stage, "rendering": rendering })
    }
}

impl PreprocessingEditor {
    fn pick(&mut self, choice: Choice, window: &mut Window, cx: &mut Context<Self>) {
        self.choice = choice;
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

    fn set_rendering(&mut self, rendering: usize, window: &mut Window, cx: &mut Context<Self>) {
        self.compact = rendering == 1;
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

    /// The stage's text in the shown rendering, and whether it is in fact
    /// the reason there is no text.
    fn text<'a>(&self, stage: &'a Snapshot) -> (&'a str, bool) {
        match self.compact {
            true => (&stage.compact, stage.compact_error.is_some()),
            false => (&stage.ordered, stage.ordered_error.is_some()),
        }
    }

    /// Put the text of the shown stage into the readout.
    fn refresh(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let text = {
            let observed = self.document.read(cx).observed();
            let case = observed.and_then(|observed| self.choice.pick(&observed.reply.cases));
            let stage = case.and_then(|case| self.stage(case));
            stage
                .map(|stage| self.text(stage).0.to_owned())
                .unwrap_or_default()
        };
        self.readout
            .update(cx, |readout, cx| readout.show(&text, true, window, cx));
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
        if case.snapshots.is_empty() {
            notes.extend(case.notes.iter().map(|note| (note.clone(), Tone::Muted)));
        }
    }

    /// The stage's changes and the whole run's observations, as tight lists.
    fn lists(&self, case: &Case, stage: &Snapshot, cx: &App) -> Stateful<Div> {
        let theme = cx.theme();
        let list = |heading: String, items: &[String]| {
            let rows = items.iter().map(|item| div().child(item.clone()));
            div()
                .flex()
                .flex_col()
                .child(div().text_color(theme.muted_foreground).child(heading))
                .child(div().flex().flex_col().children(rows))
        };
        let changes = format!("Changes at {} ({})", stage.name, stage.changes.len());
        let observations = format!("Observations, whole run ({})", case.observations.len());
        div()
            .id("lists")
            .flex_none()
            .max_h_2_5()
            .overflow_y_scroll()
            .flex()
            .flex_col()
            .gap_1()
            .px_2()
            .py_1()
            .text_xs()
            .border_t_1()
            .border_color(theme.border)
            .child(list(changes, &stage.changes))
            .child(list(observations, &case.observations))
    }
}

impl Focusable for PreprocessingEditor {
    fn focus_handle(&self, cx: &App) -> FocusHandle {
        self.readout.focus_handle(cx)
    }
}

impl Render for PreprocessingEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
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
            .min_h_0()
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
        let lists = case
            .zip(stage)
            .map(|(case, stage)| self.lists(case, stage, cx));
        div()
            .size_full()
            .flex()
            .flex_col()
            .child(cases::block(notes, cx))
            .child(body)
            .children(lists)
    }
}
