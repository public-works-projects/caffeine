use super::{automatic, inspect};
use crate::trace::Trace;
use caffeine_discovery::solve_close;
use serde_json::{Value, json};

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
    Json,
}

pub struct Options<'a> {
    pub stage: Stage,
    pub limit: u32,
    pub induct: Option<&'a str>,
}

fn string(v: &Value) -> &str {
    v.as_str().unwrap_or_default()
}

fn lines(v: &Value) -> String {
    v.as_array()
        .into_iter()
        .flatten()
        .map(string)
        .collect::<Vec<_>>()
        .join("\n")
}

fn section(parts: &mut Vec<String>, title: &str, value: &Value) {
    let text = lines(value);
    if !text.is_empty() {
        parts.push(format!("[{title}]\n{text}"));
    }
}

fn discovery(case: &Value, stage: Stage, parts: &mut Vec<String>) {
    use Stage::*;
    if matches!(stage, Preprocessing | Search | All | Reconstruction) {
        parts.push(string(&case["solver"]).to_owned());
    }
    if matches!(stage, Preprocessing | All) {
        for snap in case["snapshots"].as_array().into_iter().flatten() {
            parts.push(format!(
                "[{}]\n{}",
                string(&snap["name"]),
                string(&snap["ordered"])
            ));
            section(parts, "Ordered facts", &snap["changes"]);
        }
    }
    if matches!(stage, Search | All | Preprocessing) {
        section(parts, "Observations", &case["observations"]);
    }
    if matches!(stage, Reconstruction | All) {
        section(parts, "Proposed lines", &case["lines"]);
        section(
            parts,
            "Effect in the checked preview",
            &case["preview_effects"],
        );
    }
}

fn render(case: &Value, stage: Stage) -> String {
    use Stage::*;
    let title = format!("{} / {}", string(&case["theorem"]), string(&case["name"]));
    if stage == Smt {
        return format!("; {title}\n{}(check-sat)\n(reset)\n", string(&case["smt"]));
    }
    let status = if case["checked"] == true {
        "Checked independently"
    } else {
        "Open"
    };
    let mut parts = vec![title, status.into()];
    section(
        &mut parts,
        "Preview assumes earlier edits to",
        &case["dependencies"],
    );
    if matches!(stage, Core | Query | All) {
        parts.extend([string(&case["input"]).to_owned(), lines(&case["steps"])]);
        section(&mut parts, "Proof lines", &case["effects"]);
        section(
            &mut parts,
            "Excluded from automatic ground checking",
            &case["omitted"],
        );
    }
    let diagnosis = string(&case["diagnostic"]);
    if !diagnosis.is_empty() {
        parts.push(format!("[Submitted proof]\n{diagnosis}"));
    }
    if stage != Core {
        section(&mut parts, "Query limitations", &case["warnings"]);
        section(&mut parts, "Names", &case["aliases"]);
    }
    if matches!(stage, Query | All) {
        parts.push(format!("[Query]\n{}", string(&case["query"])));
    }
    section(&mut parts, "Inspection", &case["notes"]);
    discovery(case, stage, &mut parts);
    parts.retain(|s| !s.is_empty());
    parts.join("\n") + "\n"
}

pub fn search(source: &str, selected: Option<&str>, opts: Options<'_>) -> Result<String, String> {
    use Stage::*;
    let trace = Trace::default();
    let expanded;
    let input = if let Some(var) = opts.induct {
        let step = trace.start(
            "scaffold",
            json!({"variable":var, "selected":selected, "bytes":source.len()}),
        );
        expanded = automatic::scaffold(source, selected, var)?;
        step.finish("ok", json!({"bytes":expanded.len()}));
        &expanded
    } else {
        source
    };
    let mut report = inspect(
        input,
        selected,
        !matches!(opts.stage, Core | Query | Smt),
        opts.limit,
        &mut solve_close,
        &trace,
    )?;
    if opts.stage == Json {
        trace.attach(&mut report);
        if opts.induct.is_some() {
            report["trace"]["base"] = json!({"kind":"scaffold", "source":input});
        }
        return Ok(report.to_string() + "\n");
    }
    if opts.stage == Proof {
        if report["checked"] == true {
            return Ok(input.to_owned());
        }
        if let Some(proof) = report["proposal"].as_str() {
            return Ok(proof.to_owned());
        }
    }
    let cases = report["cases"]
        .as_array()
        .ok_or("Missing inspected cases")?;
    let mut text = cases
        .iter()
        .map(|case| render(case, opts.stage))
        .collect::<String>();
    if opts.stage == Smt
        && let Some(case) = cases.iter().find(|c| string(&c["smt"]).is_empty())
    {
        return Err(format!("Query unavailable. {}", lines(&case["warnings"])));
    }
    if opts.stage == All
        && let Some(proof) = report["proposal"].as_str()
    {
        text.push_str(&format!("\n[Independently checked preview]\n{proof}"));
    }
    if opts.stage == Proof {
        return Err(format!("{}\n{text}", string(&report["summary"])));
    }
    Ok(text)
}
