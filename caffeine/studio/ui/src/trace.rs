//! The record of one run, as the language serialises it with a reply, and
//! the rows a view of it lists. No language logic here: a step's kind,
//! outcome and payloads are the language's own, and a kind this file has
//! no words for is shown as it is spelled.
//!
//! The rows are the steps in the order they started, each with its depth
//! under the step that encloses it and its own inclusive time, so that a
//! list or a timeline can be drawn from the same rows.

use serde::Deserialize;
use serde_json::Value;

use crate::focus::Span;

#[derive(Clone, Debug, Default, Deserialize)]
pub struct Trace {
    /// In start order; a step's id is its index.
    #[serde(default)]
    pub steps: Vec<Step>,
    /// The tentative insertions, in order.
    #[serde(default)]
    pub edits: Vec<Edit>,
    /// Nested steps past the limit on detail, which are counted only.
    #[serde(default)]
    pub omitted_steps: usize,
    /// The step that was the first solver call the worker made since it
    /// started, when it is in this run. The studio's own worker adds it:
    /// the solver starts up inside that call.
    #[serde(default, rename = "studio_first_solver_call")]
    pub first_solver_call: Option<usize>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Step {
    pub kind: String,
    /// The step that encloses this one.
    pub parent: Option<usize>,
    /// The work done before this step in the same scope, failed or not.
    #[serde(default)]
    pub depends_on: Vec<usize>,
    /// Indices into the reply's cases and groups.
    pub case: Option<usize>,
    pub group: Option<usize>,
    #[serde(default)]
    pub input: Value,
    #[serde(default)]
    pub outcome: String,
    #[serde(default)]
    pub output: Value,
    #[serde(default)]
    pub cost: Cost,
}

#[derive(Clone, Debug, Default, Deserialize)]
pub struct Cost {
    /// Microseconds, with everything nested in the step.
    pub elapsed_us: Option<u64>,
    /// Microseconds from the start of the run, when the reply has them.
    #[serde(default)]
    pub start_us: Option<u64>,
    /// Local to the kind. A solver step has its limit and its count here.
    #[serde(default)]
    pub work: Value,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Edit {
    /// The text put in, or how much of it was left out of the record.
    #[serde(default)]
    pub text: Value,
    /// Where the text went, in the revision the edit made.
    pub inserted: Option<Span>,
    /// Each line put in, with the steps it came from.
    pub lines: Option<Vec<Line>>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Line {
    /// Counted from zero within the insertion.
    pub line: usize,
    pub producer: Option<usize>,
    pub choice: Option<usize>,
    /// The line without its indentation, in the revision the edit made.
    pub range: Span,
}

/// One step as a view lists it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Row {
    pub step: usize,
    /// How many steps enclose it.
    pub depth: usize,
    /// Whether steps are nested in it.
    pub parent: bool,
    pub elapsed_us: Option<u64>,
    /// Microseconds from the start of the run to the start of the step:
    /// with the time it took, where it lies on a line of the whole run.
    pub start_us: Option<u64>,
}

/// What the header says of a run.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Totals {
    pub steps: usize,
    pub solver_calls: usize,
    /// The time of the steps nothing encloses. Nested times are inside
    /// these and are not added again.
    pub top_level_us: u64,
    pub omitted_steps: usize,
}

/// How a step ended, for how its row is drawn. A word this file does not
/// know is drawn plainly and still shown.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Fate {
    Good,
    Plain,
    Open,
    Failed,
    Abandoned,
    Skipped,
}

impl Step {
    pub fn fate(&self) -> Fate {
        match self.outcome.as_str() {
            "accepted" | "checked" => Fate::Good,
            "open" => Fate::Open,
            "rejected" | "input-error" => Fate::Failed,
            "abandoned" => Fate::Abandoned,
            "skipped" => Fate::Skipped,
            _ => Fate::Plain,
        }
    }

    pub fn solver(&self) -> bool {
        self.kind == "solver"
    }

    /// Of a solver step: the resource count observed and the limit set.
    pub fn resources(&self) -> Option<(Option<u64>, Option<u64>)> {
        let count = |key: &str| self.cost.work.get(key).and_then(Value::as_u64);
        self.solver()
            .then(|| (count("rlimit_count"), count("rlimit")))
    }
}

impl Trace {
    /// How many steps enclose `step`.
    pub fn depth(&self, step: usize) -> usize {
        let mut depth = 0;
        let mut at = self.steps.get(step).and_then(|step| step.parent);
        // A parent starts before its children, so this ends.
        while let Some(parent) = at.filter(|parent| *parent < step && depth < self.steps.len()) {
            depth += 1;
            at = self.steps[parent].parent.filter(|above| *above < parent);
        }
        depth
    }

    /// Whether `step` is `ancestor` or nested in it, however deep.
    pub fn within(&self, step: usize, ancestor: usize) -> bool {
        let mut at = Some(step);
        while let Some(here) = at {
            if here == ancestor {
                return true;
            }
            at = (self.steps.get(here))
                .and_then(|step| step.parent)
                .filter(|parent| *parent < here);
        }
        false
    }

    pub fn rows(&self) -> Vec<Row> {
        let mut parents = vec![false; self.steps.len()];
        for step in &self.steps {
            if let Some(parent) = step.parent.filter(|parent| *parent < parents.len()) {
                parents[parent] = true;
            }
        }
        let rows = self.steps.iter().enumerate().map(|(at, step)| Row {
            step: at,
            depth: self.depth(at),
            parent: parents[at],
            elapsed_us: step.cost.elapsed_us,
            start_us: step.cost.start_us,
        });
        rows.collect()
    }

    pub fn totals(&self) -> Totals {
        let top = self.steps.iter().filter(|step| step.parent.is_none());
        Totals {
            steps: self.steps.len(),
            solver_calls: self.steps.iter().filter(|step| step.solver()).count(),
            top_level_us: top.filter_map(|step| step.cost.elapsed_us).sum(),
            omitted_steps: self.omitted_steps,
        }
    }

    /// The lines `step` produced or chose, by edit: the index of the edit
    /// and the lines' numbers within it.
    pub fn produced(&self, step: usize) -> Vec<(usize, Vec<usize>)> {
        let edits = self.edits.iter().enumerate().filter_map(|(at, edit)| {
            let lines = edit.lines.iter().flatten();
            let mine = |line: &&Line| line.producer == Some(step) || line.choice == Some(step);
            let lines: Vec<usize> = lines.filter(mine).map(|line| line.line).collect();
            (!lines.is_empty()).then_some((at, lines))
        });
        edits.collect()
    }
}

/// How many bytes the record left out, when `value` stands for a payload
/// that was too long to keep.
pub fn omitted(value: &Value) -> Option<u64> {
    let object = value.as_object().filter(|object| object.len() == 1)?;
    object.get("omitted_bytes").and_then(Value::as_u64)
}

/// A payload on one line, or how much of it was left out.
pub fn payload(value: &Value) -> Option<String> {
    match (omitted(value), value) {
        (Some(bytes), _) => Some(format!("({bytes} bytes omitted)")),
        (None, Value::Null) => None,
        (None, Value::String(text)) => Some(text.clone()),
        (None, value) => Some(value.to_string()),
    }
}

/// A payload as rows of key and value, when it is an object that came
/// whole: a value is one line, or one line for each text of a list of
/// texts. Anything else is left to [`payload`].
pub fn fields(value: &Value) -> Option<Vec<(&str, Vec<String>)>> {
    if omitted(value).is_some() {
        return None;
    }
    let rows = value.as_object()?.iter().map(|(key, value)| {
        let texts = value
            .as_array()
            .filter(|all| !all.is_empty())
            .and_then(|all| {
                let texts = all.iter().map(|one| one.as_str().map(str::to_owned));
                texts.collect::<Option<Vec<String>>>()
            });
        let lines = match (texts, value) {
            (Some(texts), _) => texts,
            (None, Value::Null) => vec!["none".to_owned()],
            (None, Value::Bool(true)) => vec!["yes".to_owned()],
            (None, Value::Bool(false)) => vec!["no".to_owned()],
            (None, Value::String(text)) => vec![text.clone()],
            (None, value) => vec![value.to_string()],
        };
        (key.as_str(), lines)
    });
    Some(rows.collect())
}

/// Inclusive microseconds as milliseconds.
pub fn milliseconds(us: u64) -> String {
    format!("{:.1} ms", us as f64 / 1000.)
}
