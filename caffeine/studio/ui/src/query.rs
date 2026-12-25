//! The query editor: what the Steps writer sends Z3, as Caffeine text or as the
//! SMT-LIB script itself. A read-only view onto the solver's reply.

use std::rc::Rc;

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::{Value, json};

use crate::{
    cases::{self, Notes, Tone},
    controls,
    document::Document,
    editor::{Control, Editor, EditorCtx},
    readout::Readout,
    suggestion::Case,
};

const FORMS: [&str; 2] = ["Caffeine", "SMT-LIB"];

pub struct QueryEditor {
    document: Entity<Document>,
    readout: Entity<Readout>,
    /// The view's own focus: the readout is not always drawn.
    focus: FocusHandle,
    /// Show the SMT-LIB script rather than its Caffeine rendering.
    smt: bool,
    /// Which of the queries of the run is shown, counted from zero.
    page: usize,
    changed: Rc<dyn Fn(&mut App)>,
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
            smt: saved["form"].as_str() == Some("smt"),
            page: 0,
            changed: ctx.changed.clone(),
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
        cases::written_subject(self.document.read(cx))
    }

    fn controls(&mut self, _: &mut Window, cx: &mut Context<Self>) -> Vec<Control> {
        let form = controls::switch("Form", &FORMS, self.smt as usize, Self::set_form, cx);
        let pages = self.pages(cx);
        if pages < 2 {
            return vec![form];
        }
        let names: Vec<String> = (1..=pages).map(|page| page.to_string()).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let at = self.page.min(pages - 1);
        let page = controls::switch("Query", &names, at, Self::set_page, cx);
        vec![page, form]
    }

    fn save(&self, _: &App) -> Value {
        let form = if self.smt { "smt" } else { "caffeine" };
        json!({ "form": form })
    }
}

impl QueryEditor {
    /// How many queries the run made.
    fn pages(&self, cx: &App) -> usize {
        let observed = self.document.read(cx).observed();
        observed.map_or(0, |observed| observed.reply.cases.len())
    }

    /// The query shown: the one chosen, or the last when there are fewer.
    fn case<'a>(&self, cases: &'a [Case]) -> Option<&'a Case> {
        cases.get(self.page).or(cases.last())
    }

    fn set_page(&mut self, page: usize, window: &mut Window, cx: &mut Context<Self>) {
        self.page = page;
        self.refresh(window, cx);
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

    /// Put the text of the query, in the shown form, into the readout.
    fn refresh(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let text = {
            let observed = self.document.read(cx).observed();
            let case = observed.and_then(|observed| self.case(&observed.reply.cases));
            case.map(|case| self.text(case).to_owned())
                .unwrap_or_default()
        };
        // A query with no Caffeine form is shown as the script Z3 was given.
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
    fn facts(&self, case: &Case, pages: usize, notes: &mut Notes) {
        let which = match pages > 1 {
            true => format!(" · query {} of {pages}", self.page.min(pages - 1) + 1),
            false => String::new(),
        };
        let sent = match case.solver.is_empty() {
            false => case.solver.clone(),
            true => "not sent to Z3".to_owned(),
        };
        let counts = format!(
            "{}{} · lines {} · assertions {} · {sent}",
            cases::label(case),
            which,
            self.text(case).lines().count(),
            case.origins.len(),
        );
        notes.push((counts, Tone::Plain));
        notes.extend(cases::raw_answer(case));
    }
}

/// Why each assertion and each declaration is in the query, as the reply
/// gives it. Both lists are numbered in the order of the text.
fn reasons(case: &Case, cx: &App) -> Stateful<Div> {
    let theme = cx.theme();
    let list = |heading: String, reasons: &[String]| {
        let rows = reasons.iter().enumerate().map(|(at, reason)| {
            (div().flex().gap_x_2())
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
        .child(list(assertions, &case.origins))
        .child(list(declarations, &case.declaration_origins))
}

impl Focusable for QueryEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

impl Render for QueryEditor {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let document = self.document.read(cx);
        let observed = document.observed();
        let cases = observed.as_ref().map(|observed| &observed.reply.cases[..]);
        let case = cases.and_then(|cases| self.case(cases));
        let mut notes = cases::standing(document);
        if let Some(case) = case {
            self.facts(case, cases.map_or(0, <[Case]>::len), &mut notes);
        }
        let stale = observed.is_some_and(|observed| observed.stale);
        let body = div()
            .flex_1()
            .min_h(cases::BODY)
            .overflow_hidden()
            .when(stale, |body| body.opacity(0.5))
            .when(case.is_some(), |body| body.child(self.readout.clone()));
        div()
            .track_focus(&self.focus)
            .size_full()
            .overflow_hidden()
            .flex()
            .flex_col()
            .child(cases::block(notes, cx))
            .child(body)
            .children(case.map(|case| reasons(case, cx).when(stale, |list| list.opacity(0.5))))
    }
}
