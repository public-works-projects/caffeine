//! What a step of a run is called and drawn with, by the kind the language
//! gives it. This is the one place that says so. A step is the solver's or
//! the language's own, and its icon says which; the words say what sort of
//! work it was. A kind that is not listed is shown as it is spelled.

use crate::icons::Kind;

/// The icon and the words for a kind of step.
pub fn of(kind: &str) -> (Kind, &str) {
    let by = match kind {
        "solver" => Kind::BySolver,
        _ => Kind::ByCaffeine,
    };
    (by, words(kind))
}

fn words(kind: &str) -> &str {
    match kind {
        "solver" => "Asked Z3",
        "steps_check" => "Checked the text with Steps",
        "steps_query" => "Built the query",
        "steps_writer" => "Wrote lines from what Z3 reported",
        "steps_instance" => "Read an instance Z3 reported",
        "steps_apply" => "Worked out a line",
        "steps_equality" => "Worked out an equation",
        "steps_replay" => "Checked the whole proposal with Steps",
        "steps_branch" => "Worked on a goal under what it supposes",
        "steps_cases" => "Tried a split into two sides",
        other => other,
    }
}

/// Beside the first solver call a worker made since it started.
pub const FIRST_CALL: &str = "first Z3 call in this session (includes start-up)";

/// What a key of a step's input, output or work is called. Only keys the
/// language's interface notes explain have words of their own; any other
/// is shown as it is spelled, with spaces for its underscores.
pub fn label(key: &str) -> String {
    let known = match key {
        "rlimit" => "Z3 resource limit",
        "rlimit_count" => "Z3 resources used",
        "answer" => "Z3's answer",
        "reason_unknown" => "Z3's reason for unknown",
        _ => return key.replace('_', " "),
    };
    known.to_owned()
}
