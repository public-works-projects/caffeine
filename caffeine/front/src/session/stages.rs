use super::{automatic, evaluate};
use crate::cli::Options;
use serde_json::Value;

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
    if matches!(stage, Core | Query | All) {
        parts.extend([string(&case["input"]).to_owned(), lines(&case["steps"])]);
    }
    if matches!(stage, Query | All) {
        parts.push(string(&case["smt"]).to_owned());
    }
    if matches!(stage, Preprocessing | Search | All | Reconstruction) {
        parts.push(string(&case["solver"]).to_owned());
        parts.push(string(&case["statistics"]).to_owned());
    }
    if matches!(stage, Preprocessing | All) {
        for snap in case["snapshots"].as_array().into_iter().flatten() {
            parts.push(format!(
                "[{}]\n{}",
                string(&snap["name"]),
                string(&snap["ordered"])
            ));
        }
    }
    if matches!(stage, Search | All | Preprocessing) {
        parts.push(lines(&case["events"]));
    }
    if matches!(stage, Reconstruction | All) {
        parts.push(lines(&case["lines"]));
    }
    parts.push(string(&case["diagnostic"]).to_owned());
    parts.retain(|s| !s.is_empty());
    parts.join("\n") + "\n"
}

pub fn search(source: &str, selected: Option<&str>, opts: Options<'_>) -> Result<String, String> {
    use Stage::*;
    let expanded;
    let input = if let Some(var) = opts.induct {
        expanded = automatic::scaffold(source, selected, var)?;
        &expanded
    } else {
        source
    };
    let report = evaluate(
        input,
        selected,
        !matches!(opts.stage, Core | Query | Smt),
        opts.limit,
    )?;
    if opts.stage == Json {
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
        return Err(string(&case["diagnostic"]).into());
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
