//! Put one place of the proof to Z3, and link what it asked for. Each
//! query is one page of the reply. The same query is sent once.
use super::super::query::Names;
use super::super::{Known, Task};
use super::data::Data;
use super::form::Forms;
use super::link::{Instance, Linker, Links};
use crate::events;
use crate::solver::{Solver, call_solver};
use crate::trace::Trace;
use caffeine_view::inspection::{Prefix, Symbol, Term};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone)]
pub(super) struct Answer {
    pub rows: Vec<Rc<Instance>>,
    /// Z3 found a way for the goal to fail.
    pub fails: bool,
    /// Z3 gave up.
    pub unknown: bool,
}

pub(in super::super) struct Asker<'q, 'a> {
    pub source: &'q str,
    pub scope: &'q Prefix<'a>,
    pub trace: &'q Trace,
    pub page: Value,
    pub solve: &'q mut Solver<'q>,
    pub pages: Vec<Value>,
    pub(super) names: Names<'a>,
    pub(super) forms: Forms<'a>,
    answers: BTreeMap<String, Answer>,
    /// What may be missing from the answers.
    pub(super) gaps: Vec<&'static str>,
}

impl<'q, 'a> Asker<'q, 'a> {
    /// `page` holds what every page of the reply repeats.
    pub fn new(
        source: &'q str,
        scope: &'q Prefix<'a>,
        page: Value,
        trace: &'q Trace,
        solve: &'q mut Solver<'q>,
    ) -> Self {
        let forms = Forms::new(Data::new(scope));
        forms.read(&scope.target.statement);
        forms.keep_premises(&scope.target.statement);
        let rules = scope.rules.iter().map(|rule| &rule.statement);
        for formula in rules.chain([&scope.target.statement]) {
            forms.look_into(forms.read(formula));
        }
        Self {
            source,
            scope,
            trace,
            page,
            solve,
            pages: vec![],
            names: Names::new(scope),
            forms,
            answers: BTreeMap::new(),
            gaps: vec![],
        }
    }

    pub(super) fn ask(&mut self, task: &Task<'_, 'a>, name: &str) -> Result<Answer, String> {
        let mut page = self.page.clone();
        let goal = task.goal.to_string();
        page["name"] = json!(name);
        page["goal"] = json!(goal);
        let script = self.names.script(task, &mut page);
        if let Some(answer) = self.answers.get(&script) {
            return Ok(answer.clone());
        }
        self.trace.case(Some(self.pages.len()));
        let step = self.trace.start("query", json!({"goal":goal}));
        let opened = task.opening.into_iter().flat_map(|f| f.parts());
        let known = opened.chain(task.facts.iter().map(|Known { formula, .. }| formula));
        page["facts"] = json!(known.map(ToString::to_string).collect::<Vec<_>>());
        step.finish("ok", json!({"bytes":script.len()}));
        let answer = self.answer(script.clone(), &mut page);
        self.pages.push(page);
        let answer = answer?;
        self.answers.insert(script, answer.clone());
        Ok(answer)
    }

    fn answer(&mut self, script: String, page: &mut Value) -> Result<Answer, String> {
        let seen = call_solver(script, page, self.solve, self.trace)?;
        self.observations(&seen.events, page);
        let linker = Linker {
            scope: self.scope,
            names: &self.names,
            forms: &self.forms,
        };
        let Links {
            rows,
            skipped,
            limited,
        } = linker.collect(&seen.events, self.trace);
        let cut = seen.events.iter().any(|e| e.starts_with("truncated "));
        for (gap, text) in [
            (
                cut,
                "Z3 observations were cut short. Some instances may be missing.",
            ),
            (limited, "The finder reached its rule specialization limit."),
            (
                skipped,
                "Some Z3 requests could not be linked to typed rule instances.",
            ),
        ] {
            if gap && !self.gaps.contains(&text) {
                self.gaps.push(text);
            }
        }
        let answer = &page["solver_result"]["answer"];
        let (fails, unknown) = (answer == "sat", answer == "unknown");
        Ok(Answer {
            rows,
            fails,
            unknown,
        })
    }

    fn observations(&self, events: &[String], page: &mut Value) {
        let (kinds, mut descriptions) = events::render(events);
        for (i, event) in events.iter().enumerate() {
            if let Some(label) = kinds[i].and_then(events::queue_label)
                && let Some((id, args)) = self.names.binding(self.scope, event)
            {
                let name = self.scope.rules[id].name;
                descriptions[i] = format!("{label} · {}", Term::call(Symbol::input(name), args));
            }
        }
        page["event_kinds"] = json!(kinds);
        page["observations"] = json!(descriptions);
        page["events"] = json!(events);
    }
}
