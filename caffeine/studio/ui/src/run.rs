//! The run editor: everything one run did, in the order it did it. A run
//! is one asking of the solver's worker about the text, or one search for
//! measures, and the language records each step of it: every query put to
//! Z3 and every routine of its own. A read-only list onto that record.
//!
//! A row is a step. Rows nest as the steps did; a long run starts folded
//! below its second level. Choosing a step that belongs to a case shows
//! that case in the views of the solver's cases and points its part of the
//! text out; the lines a step put into the proposal are shown under it.

mod words;

use std::{collections::HashSet, rc::Rc};

use gpui_kit::{component::ActiveTheme, prelude::*, *};
use serde_json::{Value, json};

use crate::{
    cases::{self, Notes, Tone},
    controls,
    document::{CheckState, Document, Watch},
    editor::{Control, Editor, EditorCtx},
    icons,
    module::{Ask, Module},
    recursion::{Group, Location, Recursion},
    trace::{self, Fate, Row, Step, Trace},
};

const RUNS: [&str; 2] = ["Discovery", "Termination"];

/// A run of more steps than this starts folded.
const LONG: usize = 40;

/// Rows this deep and deeper start folded away in a long run.
const FOLDED_FROM: usize = 2;

enum Search {
    Idle,
    Pending,
    Failed(String),
    /// The record, and where the first member of each group is.
    Answered(Option<Trace>, Vec<Option<Location>>),
}

pub struct RunEditor {
    document: Entity<Document>,
    checker: Option<Rc<Module>>,
    focus: FocusHandle,
    /// Show the search for measures, not the solver's run.
    termination: bool,
    /// The step whose payloads are shown, and the steps folded or
    /// unfolded against how they start. Both are for one text.
    selected: Option<usize>,
    toggled: HashSet<usize>,
    revision: u64,
    /// The search for measures, asked only while it is shown.
    search: Search,
    asked: Option<u64>,
    changed: Rc<dyn Fn(&mut App)>,
    _task: Option<Task<()>>,
    _watch: Watch,
    _changes: Subscription,
}

impl Editor for RunEditor {
    const KIND: &'static str = "run";
    const LABEL: &'static str = "Run";

    fn build(ctx: &EditorCtx, saved: &Value, _: &mut Window, cx: &mut Context<Self>) -> Self {
        let mut this = Self {
            document: ctx.document.clone(),
            checker: ctx.checker.clone(),
            focus: cx.focus_handle(),
            termination: saved["run"].as_str() == Some("termination"),
            selected: None,
            toggled: HashSet::new(),
            revision: ctx.document.read(cx).revision(),
            search: Search::Idle,
            asked: None,
            changed: ctx.changed.clone(),
            _task: None,
            _watch: ctx.document.update(cx, |document, cx| document.watch(cx)),
            _changes: cx.observe(&ctx.document, |this, _, cx| this.follow(cx)),
        };
        this.follow(cx);
        this
    }

    fn title(&self, cx: &App) -> SharedString {
        self.document.read(cx).title()
    }

    fn controls(&mut self, _: &mut Window, cx: &mut Context<Self>) -> Vec<Control> {
        let which = self.termination as usize;
        vec![controls::switch("Run", &RUNS, which, Self::set_run, cx)]
    }

    fn save(&self, _: &App) -> Value {
        let run = if self.termination {
            "termination"
        } else {
            "discovery"
        };
        json!({ "run": run })
    }
}

impl Focusable for RunEditor {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

impl RunEditor {
    fn set_run(&mut self, which: usize, _: &mut Window, cx: &mut Context<Self>) {
        self.termination = which == 1;
        (self.selected, self.toggled) = (None, HashSet::new());
        self.follow(cx);
        (self.changed)(cx);
    }

    /// Forget what was chosen in a run about an older text, and search for
    /// measures once for each text the checker has answered for, while
    /// that search is what is shown.
    fn follow(&mut self, cx: &mut Context<Self>) {
        cx.notify();
        let document = self.document.read(cx);
        let revision = document.revision();
        if revision != self.revision {
            self.revision = revision;
            (self.selected, self.toggled) = (None, HashSet::new());
        }
        let settled = matches!(document.state(), CheckState::Answered(_));
        if !self.termination || !settled || self.asked == Some(revision) {
            return;
        }
        let Some(checker) = self.checker.clone() else {
            self.search = Search::Failed("the worker could not be started".to_owned());
            return;
        };
        self.asked = Some(revision);
        self.search = Search::Pending;
        let reply = checker.request(Ask::Termination, document.source());
        self._task = Some(cx.spawn(async move |this, cx| {
            let outcome = reply
                .await
                .unwrap_or_else(|_| Err("the worker dropped the request".to_owned()));
            let _ = this.update(cx, |this, cx| {
                // A reply for a text that has since changed is dropped.
                if this.asked != Some(this.document.read(cx).revision()) {
                    return;
                }
                this.search = match outcome.and_then(|json| Recursion::parse(&json)) {
                    Ok(reply) => {
                        let first = |group: &Group| group.locations.first().cloned();
                        let places = reply.groups.iter().map(first).collect();
                        Search::Answered(reply.trace, places)
                    }
                    Err(message) => Search::Failed(message),
                };
                cx.notify();
            });
        }));
    }

    /// The record shown, whether it is for an older text, and where things
    /// stand when there is none.
    fn record(&self, cx: &App) -> (Option<Trace>, bool, Notes) {
        let document = self.document.read(cx);
        if !self.termination {
            let observed = document.observed();
            let stale = observed.as_ref().is_some_and(|observed| observed.stale);
            let trace = observed.and_then(|observed| observed.reply.trace.clone());
            return (trace, stale, cases::standing(document));
        }
        let stale = self.asked != Some(document.revision());
        let (trace, note) = match &self.search {
            Search::Idle => (None, Some(("Waiting for the check.", Tone::Muted))),
            Search::Pending => (None, Some(("Searching…", Tone::Muted))),
            Search::Failed(message) => (None, Some((message.as_str(), Tone::Danger))),
            Search::Answered(trace, _) => (trace.clone(), None),
        };
        let mut notes: Notes = note
            .into_iter()
            .map(|(text, tone)| (text.to_owned(), tone))
            .collect();
        if stale && trace.is_some() {
            notes.push(("stale: from an older text".to_owned(), Tone::Warning));
        }
        (trace, stale, notes)
    }

    /// Whether the steps nested in `row` are listed.
    fn open(&self, row: &Row, long: bool) -> bool {
        let starts_open = !long || row.depth + 1 < FOLDED_FROM;
        starts_open != self.toggled.contains(&row.step)
    }

    fn fold(&mut self, step: usize, cx: &mut Context<Self>) {
        if !self.toggled.remove(&step) {
            self.toggled.insert(step);
        }
        cx.notify();
    }

    /// Show a step's payloads, and its case where the cases are shown.
    fn select(&mut self, step: usize, of: (Option<usize>, Option<usize>), cx: &mut Context<Self>) {
        self.selected = Some(step).filter(|_| self.selected != Some(step));
        cx.notify();
        if self.selected.is_none() {
            return;
        }
        match (self.termination, of, &self.search) {
            (false, (Some(case), _), _) => self
                .document
                .update(cx, |document, cx| document.choose_case(case, cx)),
            // A step of the search for measures leads to its group's first
            // member: to its measure, or to where one would go, and to its
            // spec when the reply places neither.
            (true, (_, Some(group)), Search::Answered(_, places)) => {
                let Some(Some(place)) = places.get(group).cloned() else {
                    return;
                };
                self.document
                    .update(cx, |document, cx| match place.measure_range {
                        Some(range) => document.go_to_offset(range.start, cx),
                        None => document.go_to(place.line, place.column, cx),
                    });
            }
            _ => {}
        }
    }

    /// What a step was about, from the parts of its input that say so.
    fn about(step: &Step) -> Option<String> {
        let said = words::ABOUT.iter().filter_map(|key| step.input.get(key));
        let said: Vec<&str> = said.filter_map(Value::as_str).take(2).collect();
        (!said.is_empty()).then(|| said.join(" · "))
    }

    fn row(&self, trace: &Trace, row: &Row, long: bool, cx: &mut Context<Self>) -> Stateful<Div> {
        let step = &trace.steps[row.step];
        let (at, of) = (row.step, (step.case, step.group));
        let theme = cx.theme();
        let (dim, mono) = (theme.muted_foreground, theme.mono_font_family.clone());
        let first = (trace.first_solver_call == Some(at))
            .then(|| div().text_color(dim).child(words::FIRST_CALL));
        let (hovered, plain) = (theme.secondary, theme.foreground);
        let (icon, said) = words::of(&step.kind);
        let fate = step.fate();
        let color = match fate {
            Fate::Good => theme.success,
            Fate::Failed => theme.danger,
            Fate::Abandoned | Fate::Open => theme.warning,
            Fate::Skipped => dim,
            Fate::Plain => plain,
        };
        // A step that did not come through is kept, and steps back.
        let fell = matches!(fate, Fate::Failed | Fate::Abandoned | Fate::Skipped);
        let fold = match (row.parent, self.open(row, long)) {
            (false, _) => "",
            (true, true) => "-",
            (true, false) => "+",
        };
        let fold = (div().id(("fold", at)).w(px(10.)).flex_none())
            .font_family(mono.clone())
            .child(fold)
            .when(row.parent, |fold| {
                fold.on_click(cx.listener(move |this, _, _, cx| {
                    cx.stop_propagation();
                    this.fold(at, cx);
                }))
            });
        let reason = step.output.get("reason").and_then(Value::as_str);
        let outcome = match reason {
            Some(reason) => format!("{} ({reason})", step.outcome),
            None => step.outcome.clone(),
        };
        let resources = step.resources().map(|(seen, limit)| {
            let count =
                |count: Option<u64>| count.map_or("?".to_owned(), |count| count.to_string());
            format!("rlimit {} of {}", count(seen), count(limit))
        });
        let time = row.elapsed_us.map(trace::milliseconds);
        let about = Self::about(step).map(|about| {
            (div().min_w_0().font_family(mono.clone()))
                .text_color(dim)
                .child(about)
        });
        let words = (div().flex().flex_wrap().gap_x_2().min_w_0().flex_1())
            .child(
                div()
                    .when(fell, |said| said.text_color(dim))
                    .child(said.to_owned()),
            )
            .children(about)
            .child(div().text_color(color).child(outcome))
            .children(first);
        let figures = (div().flex().flex_none().gap_x_2().font_family(mono))
            .children(resources.map(|resources| div().text_color(dim).child(resources)))
            .children(time);
        (div().id(("step", at)).flex().items_start().gap_x_2())
            .pl(px(8. + 14. * row.depth as f32))
            .pr_2()
            .cursor_pointer()
            .hover(move |row| row.bg(hovered))
            .when(self.selected == Some(at), |row| row.bg(hovered))
            .on_click(cx.listener(move |this, _, _, cx| this.select(at, of, cx)))
            .child(fold)
            .child(icons::named("kind", icon, step.kind.clone()))
            .child(words)
            .child(figures)
    }

    /// Under the chosen step: what it was given and gave, what it waited
    /// for, and the lines it put into the proposal, set among the lines
    /// that went in with them.
    fn detail(&self, trace: &Trace, row: &Row, cx: &App) -> Div {
        let step = &trace.steps[row.step];
        let theme = cx.theme();
        let (dim, plain) = (theme.muted_foreground, theme.foreground);
        let payloads = [
            ("given", &step.input),
            ("gave", &step.output),
            ("work", &step.cost.work),
        ];
        // A payload that came whole is a row for each key; one that was
        // left out, or is not an object, is a line as it stands.
        let payloads = payloads.into_iter().filter_map(|(name, value)| {
            let part = div().w(px(44.)).flex_none().child(name);
            let Some(fields) = trace::fields(value) else {
                let text = trace::payload(value)?;
                return Some(div().flex().child(part).child(text));
            };
            if fields.is_empty() {
                return None;
            }
            let rows = fields.into_iter().map(|(key, lines)| {
                (div().flex().gap_x_2())
                    .child(div().w(px(190.)).flex_none().child(words::label(key)))
                    .child(
                        (div().flex_1().min_w_0().flex().flex_col())
                            .text_color(plain)
                            .children(lines.into_iter().map(|line| div().child(line))),
                    )
            });
            let rows = div().flex_1().min_w_0().flex().flex_col().children(rows);
            Some(div().flex().child(part).child(rows))
        });
        let after = step.depends_on.iter().map(|before| {
            let kind = trace.steps.get(*before).map(|step| step.kind.as_str());
            format!("{} {}", before + 1, words::of(kind.unwrap_or_default()).1)
        });
        let after: Vec<String> = after.collect();
        let started = (step.cost.start_us).map(|start| {
            div().child(format!(
                "started {} into the run",
                trace::milliseconds(start)
            ))
        });
        let after =
            (!after.is_empty()).then(|| div().child(format!("after step {}", after.join(", "))));
        let produced = trace.produced(row.step).into_iter().map(|(edit, lines)| {
            let edit = &trace.edits[edit];
            let heading = div().child("lines it put into the proposal");
            let Some(text) = edit.text.as_str() else {
                let left_out = trace::payload(&edit.text).unwrap_or_default();
                return div().child(heading).child(left_out);
            };
            let rows = text.trim_end().split('\n').enumerate().map(|(at, line)| {
                let mine = lines.contains(&at);
                (div().pl_2())
                    .text_color(if mine { plain } else { dim })
                    .when(mine, |line| line.bg(theme.secondary))
                    .child(line.to_owned())
            });
            div().child(heading).children(rows)
        });
        (div().flex().flex_col())
            .pl(px(46. + 14. * row.depth as f32))
            .pr_2()
            .pb_1()
            .font_family(theme.mono_font_family.clone())
            .text_color(dim)
            .children(started)
            .children(payloads)
            .children(after)
            .children(produced)
    }
}

/// The header line: how much the run did.
fn totals(trace: &Trace) -> String {
    let totals = trace.totals();
    let plural = |count: usize, one: &str, many: &str| match count {
        1 => format!("1 {one}"),
        count => format!("{count} {many}"),
    };
    let mut line = format!(
        "{} · {} · {} in top-level steps",
        plural(totals.steps, "step", "steps"),
        plural(totals.solver_calls, "solver call", "solver calls"),
        trace::milliseconds(totals.top_level_us)
    );
    if totals.omitted_steps > 0 {
        line.push_str(&format!(
            " · {} omitted",
            plural(totals.omitted_steps, "step", "steps")
        ));
    }
    line
}

impl Render for RunEditor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        // Nothing of the other checker's is shown while Steps is chosen.
        // The search for measures is the default checker's alone; the
        // run of the Steps writer is shown as any run is.
        if self.document.read(cx).steps() && self.termination {
            return cases::beside_steps(&self.focus, cases::NO_MEASURES, cx);
        }
        self.usual(window, cx).into_any_element()
    }
}

impl RunEditor {
    /// The view while the default checker is the one chosen.
    fn usual(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let (trace, stale, mut notes) = self.record(cx);
        match &trace {
            Some(trace) => notes.push((totals(trace), Tone::Plain)),
            None if notes.is_empty() => {
                notes.push((
                    "The reply has no record of its run.".to_owned(),
                    Tone::Muted,
                ));
            }
            None => {}
        }
        let mut body = (div().flex().flex_col().py_1()).when(stale, |body| body.opacity(0.5));
        if let Some(trace) = &trace {
            let long = trace.steps.len() > LONG;
            // Everything nested in a folded step is left out.
            let mut folded: Option<usize> = None;
            for row in trace.rows() {
                if folded.is_some_and(|depth| row.depth > depth) {
                    continue;
                }
                folded = (row.parent && !self.open(&row, long)).then_some(row.depth);
                body = body.child(self.row(trace, &row, long, cx));
                if self.selected == Some(row.step) {
                    body = body.child(self.detail(trace, &row, cx));
                }
            }
        }
        div()
            .id("run")
            .track_focus(&self.focus)
            .size_full()
            .overflow_y_scroll()
            .text_xs()
            .child(cases::block(notes, cx))
            .child(body)
    }
}
