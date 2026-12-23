//! Per-invocation profiling of untrusted discovery. Step IDs are assigned
//! on entry. A parent encloses its children, and a dependency links to the
//! preceding completed operation in that scope (including failed attempts).
//! These are control dependencies, never logical premises.
mod lines;
use serde_json::{Value, json};
use std::{cell::RefCell, time::Instant};

const DETAIL_LIMIT: usize = 4096;
const PAYLOAD_BYTES: usize = 8192;

#[derive(Default)]
struct Run {
    steps: Vec<Value>,
    parent: Option<usize>,
    previous: Option<usize>,
    case: Option<usize>,
    group: Option<usize>,
    revision: usize,
    submitted: bool,
    details: usize,
    omitted: usize,
    edits: Vec<Value>,
    interrupted: Option<Vec<Value>>,
}

pub(crate) struct Trace {
    started: Instant,
    run: RefCell<Run>,
    enabled: bool,
}

impl Default for Trace {
    fn default() -> Self {
        Self {
            started: Instant::now(),
            run: RefCell::default(),
            enabled: true,
        }
    }
}

pub(crate) struct Step<'a> {
    trace: &'a Trace,
    id: Option<usize>,
    started: Instant,
}

fn bounded(value: Value) -> Value {
    let size = value.to_string().len();
    if size > PAYLOAD_BYTES {
        json!({"omitted_bytes":size})
    } else {
        value
    }
}

impl Trace {
    pub(crate) fn disabled() -> Self {
        Self {
            enabled: false,
            ..Self::default()
        }
    }

    pub(crate) fn case(&self, index: Option<usize>) {
        self.run.borrow_mut().case = index;
    }

    pub(crate) fn group(&self, index: Option<usize>) {
        self.run.borrow_mut().group = index;
    }

    // The final dependency report always reads the submitted declarations.
    pub(crate) fn submitted(&self) {
        self.run.borrow_mut().submitted = true;
    }

    pub(crate) fn advance(&self) {
        self.run.borrow_mut().revision += 1;
    }

    pub(crate) fn start(&self, kind: &'static str, input: Value) -> Step<'_> {
        let mut step = Step {
            trace: self,
            id: None,
            started: Instant::now(),
        };
        if !self.enabled {
            return step;
        }
        let mut run = self.run.borrow_mut();
        if run.parent.is_some() {
            if run.details >= DETAIL_LIMIT {
                run.omitted += 1;
                return step;
            }
            run.details += 1;
        }
        let id = run.steps.len();
        let row = json!({
            "id": id, "kind": kind, "case": run.case, "group": run.group,
            "revision": if run.submitted {0} else {run.revision}, "parent": run.parent,
            "depends_on": run.previous.into_iter().collect::<Vec<_>>(),
            "input": bounded(input), "outcome": "abandoned", "output": null,
            "cost": {
                "start_us":step.started.duration_since(self.started).as_micros(),
                "elapsed_us":null,"work":null
            }
        });
        run.steps.push(row);
        run.parent = Some(id);
        run.previous = None;
        step.id = Some(id);
        step
    }

    pub(crate) fn edit(
        &self,
        at: usize,
        inserted: &str,
        original: Option<usize>,
        replay: Option<usize>,
    ) {
        let mut run = self.run.borrow_mut();
        let lines = replay.map(|id| lines::inserted(&run.steps, id, at, inserted));
        let entry = json!({
            "case": run.case, "before": run.revision, "after": run.revision + 1,
            "submitted_offset": original, "inserted": at..at + inserted.len(), "text":bounded(json!(inserted)), "replay": replay, "lines":lines,
        });
        run.edits.push(entry);
        run.revision += 1;
    }

    pub(crate) fn interrupted(&self, pages: Vec<Value>) {
        self.run.borrow_mut().interrupted = Some(pages);
    }

    pub(crate) fn attach(self, result: &mut Value) {
        let mut run = self.run.into_inner();
        if let Some(pages) = run.interrupted {
            result["cases"] = Value::Array(pages);
        }
        for edit in &mut run.edits {
            if let Some(case) = edit["case"].as_u64()
                && result["cases"].get(case as usize).is_none()
            {
                edit["case"] = Value::Null;
            }
        }
        for step in &mut run.steps {
            for (key, list) in [("case", "cases"), ("group", "groups")] {
                let Some(index) = step[key].as_u64() else {
                    continue;
                };
                let Some(row) = result
                    .get_mut(list)
                    .and_then(|rows| rows.get_mut(index as usize))
                else {
                    // An interrupted evaluation may never have committed its page.
                    step[key] = Value::Null;
                    continue;
                };
                if row.get("trace_steps").is_none() {
                    row["trace_steps"] = json!([]);
                }
                if let Some(ids) = row["trace_steps"].as_array_mut() {
                    ids.push(step["id"].clone());
                }
            }
        }
        let mut trace = json!({
            "base":{"kind":"submitted"}, "elapsed_us": self.started.elapsed().as_micros(),
            "omitted_steps":run.omitted, "detail_limit": DETAIL_LIMIT,
            "revision": run.revision, "edits":run.edits
        });
        trace["steps"] = Value::Array(run.steps);
        result["trace"] = trace;
    }
}

impl Step<'_> {
    pub(crate) fn id(&self) -> Option<usize> {
        self.id
    }

    pub(crate) fn cost(&self, work: Value) {
        if let Some(id) = self.id {
            self.trace.run.borrow_mut().steps[id]["cost"]["work"] = bounded(work);
        }
    }

    pub(crate) fn reject(&self, error: &str) {
        self.record("rejected", json!({"error":error}));
    }

    pub(crate) fn finish(self, outcome: &str, output: Value) {
        self.record(outcome, output);
    }

    fn record(&self, outcome: &str, output: Value) {
        if let Some(id) = self.id {
            let mut run = self.trace.run.borrow_mut();
            run.steps[id]["outcome"] = json!(outcome);
            run.steps[id]["output"] = bounded(output);
        }
    }
}

impl Drop for Step<'_> {
    fn drop(&mut self) {
        if let Some(id) = self.id {
            let mut run = self.trace.run.borrow_mut();
            run.steps[id]["cost"]["elapsed_us"] = json!(self.started.elapsed().as_micros());
            run.parent = run.steps[id]["parent"].as_u64().map(|n| n as usize);
            run.previous = Some(id);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clipping_detail_does_not_erase_final_outcomes_or_invent_links() {
        let trace = Trace::default();
        let search = trace.start("search", json!("x".repeat(PAYLOAD_BYTES)));
        trace.run.borrow_mut().details = DETAIL_LIMIT;
        trace
            .start("trial", Value::Null)
            .finish("rejected", Value::Null);
        search.finish("open", Value::Null);
        trace
            .start("result", Value::Null)
            .finish("open", Value::Null);
        let mut result = json!({});
        trace.attach(&mut result);
        let trace = &result["trace"];
        assert_eq!(trace["omitted_steps"], 1);
        assert_eq!(
            trace["steps"][0]["input"]["omitted_bytes"],
            PAYLOAD_BYTES + 2
        );
        assert_eq!(trace["steps"][1]["depends_on"], json!([0]));
        assert!(trace["steps"][1]["parent"].is_null());
    }
}
