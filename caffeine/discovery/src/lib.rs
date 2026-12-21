#![forbid(unsafe_code)]

mod process;
mod query;
mod reconstruct;
mod z3text;

use caffeine_kernel::{Obligation, syntax::Hint};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    Core,
    Query,
    Smt,
    Preprocessing,
    Search,
    Reconstruction,
    Proof,
    All,
}

impl Stage {
    pub fn offline(self) -> bool {
        matches!(self, Self::Core | Self::Query | Self::Smt)
    }
    pub fn diagnostic(self) -> bool {
        matches!(self, Self::Search | Self::Preprocessing)
    }
}

pub struct Attempt {
    pub text: String,
    pub proof: Option<String>,
}

fn describe(observed: &process::Observation) -> Result<(&str, String), String> {
    let mut lines = observed.output.lines();
    let verdict = lines.next().unwrap_or_default().trim();
    if !matches!(verdict, "sat" | "unsat" | "unknown") || observed.output.contains("(error") {
        return Err(format!("Z3 query failed: {}", observed.output.trim()));
    }
    let mut summary = format!("Z3 {verdict} (run {})", observed.run);
    if verdict == "unknown" {
        let reason = lines
            .find(|s| s.contains(":reason-unknown"))
            .unwrap_or("reason unavailable");
        summary.push_str(&format!(" {reason}"));
    }
    if let Some(count) = observed
        .output
        .split(":rlimit-count")
        .nth(1)
        .and_then(|s| s.split_whitespace().next())
    {
        summary.push_str(&format!(", resources {}", count.trim_end_matches(')')));
    }
    if verdict == "sat" {
        summary.push_str(" (abstract query only)");
    }
    Ok((verdict, summary))
}

fn show_snapshot(observed: &process::Observation, text: &mut String) {
    match observed.events.iter().find(|e| e.starts_with("snapshot ")) {
        Some(boundary) => text.push_str(&format!(
            "first classic SMT assertion reduction: {boundary}\n"
        )),
        None => text.push_str("snapshot unavailable: no observed assertion reduction\n"),
    }
    for raw in &observed.assertions {
        let expr = z3text::render(raw).unwrap_or_else(|_| format!("[raw SMT-LIB] {raw}"));
        text.push_str(&format!("assert {expr}\n"));
    }
}

fn report_header(goal: &Obligation, stage: Stage) -> String {
    let case = goal
        .case
        .as_deref()
        .map(|c| format!(" / {c}"))
        .unwrap_or_default();
    let label = format!("{}{}", goal.theorem, case);
    if stage == Stage::Smt {
        format!("; {label}\n")
    } else {
        format!("{label}  [{}]\n", format!("{stage:?}").to_lowercase())
    }
}

fn observe(
    observed: &process::Observation,
    stage: Stage,
    text: &mut String,
) -> Vec<z3text::Binding> {
    let all = stage == Stage::All;
    if observed.events.iter().any(|e| e.starts_with("truncated ")) {
        text.push_str("incomplete trace (observation limit)\n");
    }
    if all || stage == Stage::Preprocessing {
        show_snapshot(observed, text);
    }
    if all {
        text.push_str("\n[search]\n");
    }
    let mut bindings = vec![];
    for (idx, raw) in observed.events.iter().enumerate() {
        let (shown, binding) = z3text::event(raw);
        if stage == Stage::Search || all {
            text.push_str(&format!("{:>4}  {shown}\n", idx + 1));
        }
        if raw.starts_with("requested ")
            && let Some(binding) = binding
        {
            bindings.push(binding);
        }
    }
    if stage == Stage::Search || all {
        text.push_str("requested = attempt to internalize an instance. A request does not establish assertion.\n");
    }
    bindings
}

fn finish(
    goal: &Obligation,
    stage: Stage,
    mut text: String,
    verdict: &str,
    bindings: &[z3text::Binding],
) -> Result<Attempt, String> {
    if verdict != "unsat" {
        let tip = if verdict == "sat" && goal.case.is_none() {
            "For a recursive datatype, try --induct auto. Inspect the selected premises and triggers."
        } else {
            "Inspect the selected premises, triggers and resource budget."
        };
        return Err(format!("{text}Obligation remains open. {tip}"));
    }
    let proof = reconstruct::reconstruct(goal, bindings)
        .map_err(|e| format!("{text}reconstruction gap: {e}"))?;
    if stage == Stage::All {
        text.push_str("\n[reconstruction]\n");
    }
    if !stage.diagnostic() {
        text.push_str(&format!(
            "{} source-shaped binding hints\nexact {proof}\n",
            bindings.len()
        ));
    }
    Ok(Attempt {
        text,
        proof: Some(proof),
    })
}

pub fn attempt(
    mut goal: Obligation,
    hints: &[Hint],
    stage: Stage,
    limit: u32,
    need_proof: bool,
) -> Result<Attempt, String> {
    let mut text = report_header(&goal, stage);
    let view = |text| Ok(Attempt { text, proof: None });
    if stage == Stage::Core {
        text.push_str(&goal.original);
        return view(text);
    }
    let query = query::lower(&mut goal, hints, limit)?;
    if stage == Stage::Query || stage == Stage::Smt {
        text.push_str(if stage == Stage::Query {
            &query.display
        } else {
            &query.script
        });
        return view(text);
    }
    if stage == Stage::All {
        text.push_str(&format!(
            "\n[core]\n{}\n\n[query]\n{}\n[preprocessing]\n",
            goal.original, query.display
        ));
    }
    let observed = process::solve(query.script)?;
    let (verdict, outcome) = describe(&observed)?;
    text.push_str(&format!("{outcome}\n"));
    let bindings = observe(&observed, stage, &mut text);
    if need_proof {
        finish(&goal, stage, text, verdict, &bindings)
    } else {
        view(text)
    }
}
