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
        "parse" => "Read the text",
        "scaffold" => "Laid out the induction",
        "submitted_replay" => "Replayed the text as submitted",
        "prefix_replay" => "Replayed the lines before",
        "bare_close" => "Tried the close as it stands",
        "hint_replay" => "Replayed candidate lines",
        "arithmetic_replay" => "Replayed the arithmetic",
        "edit_replay" => "Replayed the edit",
        "proposal_replay" => "Replayed the whole proposal",
        "recursive_replay" => "Replayed a recursive use",
        "recursive_split_replay" => "Replayed the split",
        "recursive_arithmetic_replay" => "Replayed arithmetic for a use",
        "solver" => "Asked Z3",
        "hint_candidates" => "Sorted candidate lines",
        "recursive_search" => "Searched for recursive uses",
        "recursive_candidate" => "Tried candidate use",
        "recursive_arithmetic_search" => "Searched for arithmetic",
        "recursive_split" => "Searched for a split",
        "recursive_guard" => "Tried a guard",
        "recursive_arm" => "Worked on an arm",
        "arithmetic" => "Looked for an arithmetic line",
        "decrease_arithmetic" => "Arithmetic for a decrease",
        "recursive_arithmetic" => "Arithmetic after a use",
        "decrease_working" => "Wrote the decrease check",
        "recursive_decrease" => "Worked on the decrease",
        "termination_groups" => "Found the recursive groups",
        "termination_check" => "Checked termination",
        "call_table" => "Compared each call",
        "measure_search" => "Searched for a measure",
        "measure_family" => "Tried a family of measures",
        "measure_validation" => "Validated the measure",
        "termination_replay" => "Replayed with the measures",
        "measure_edit" => "Wrote the decreases lines",
        "steps_check" => "Checked the text with Steps",
        "steps_query" => "Built the query",
        "steps_writer" => "Wrote lines from what Z3 reported",
        "steps_instance" => "Read an instance Z3 reported",
        "steps_apply" => "Worked out a line",
        "steps_replay" => "Checked the whole proposal with Steps",
        "steps_branch" => "Worked on a goal under what it supposes",
        "steps_cases" => "Tried a split into two sides",
        "goals" => "Listed the goals",
        "refresh" => "Looked at the arm again",
        "query" => "Built the query",
        "observation" => "Read what Z3 reported",
        "reconstruction" => "Rebuilt lines from the answer",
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

/// The parts of a step's input that say what it was about, in the order
/// they are shown. Only the first two present are.
pub const ABOUT: [&str; 11] = [
    "line",
    "guard",
    "statement",
    "family",
    "target",
    "theorem",
    "spec",
    "arm",
    "stage",
    "phase",
    "source",
];
