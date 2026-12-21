//! Keep the observed tree independent of annotations about the source.
//! An occurrence match describes continuity of text, never solver causality.
use super::parse;
use caffeine_discovery::snapshot;
use caffeine_kernel::close_cases;
use serde_json::{Value, json};
use std::collections::{BTreeMap, VecDeque};

fn view(raw: &str, compact: bool) -> Result<String, String> {
    snapshot::verify(raw, compact)?;
    let text = snapshot::render(raw, compact)?;
    let parsed = parse(&text)?;
    if parsed.snapshot.is_none() {
        return Err("The source reader did not preserve this snapshot".into());
    }
    let theorem = parsed.decls.last().ok_or("No snapshot theorem")?;
    close_cases(&parsed.decls, &theorem.name).map_err(|e| e.message)?;
    Ok(text)
}

fn facts(raw: &str) -> Result<Vec<String>, String> {
    let roots: Vec<Value> = serde_json::from_str(raw).map_err(|e| e.to_string())?;
    Ok(roots.into_iter().map(|v| v.to_string()).collect())
}

fn positions(labels: &[String], count: usize) -> Vec<String> {
    if labels.len() != count {
        return vec!["The number of assertions changed. Source positions are unavailable.".into()];
    }
    labels
        .iter()
        .enumerate()
        .map(|(i, name)| format!("Fact {} · {name}", i + 1))
        .collect()
}

fn compare(previous: &[String], now: &[String], prior: &str) -> Vec<String> {
    let mut places = BTreeMap::<&str, VecDeque<usize>>::new();
    for (i, fact) in previous.iter().enumerate() {
        places.entry(fact).or_default().push_back(i);
    }
    let mut notes = vec![];
    let mut kept = vec![false; previous.len()];
    for (i, fact) in now.iter().enumerate() {
        let pos = i + 1;
        if let Some(j) = places.get_mut(fact.as_str()).and_then(VecDeque::pop_front) {
            kept[j] = true;
            if j != i {
                notes.push(format!("Fact {pos} matches {prior} fact {}", j + 1));
            }
        } else {
            notes.push(format!("Fact {pos} is new or changed since {prior}"));
        }
    }
    for (i, found) in kept.iter().enumerate() {
        if !found {
            notes.push(format!(
                "{prior} fact {} no longer appears unchanged",
                i + 1
            ));
        }
    }
    if notes.is_empty() {
        notes.push(format!("All facts unchanged since {prior}"));
    }
    notes
}

pub(super) fn snapshots(assertions: &[String], origins: &[String]) -> Result<Vec<Value>, String> {
    let stages = ["Parsed", "Asserted", "Returned"];
    if assertions.len() != stages.len() {
        return Err(format!(
            "Incomplete worker capture. Expected three snapshots, received {}",
            assertions.len()
        ));
    }
    let mut previous: Option<Vec<String>> = None;
    let mut out = vec![];
    for (i, raw) in assertions.iter().enumerate() {
        let current = facts(raw)?;
        let changes = match &previous {
            None => positions(origins, current.len()),
            Some(old) => compare(old, &current, stages[i - 1]),
        };
        let mut entry = json!({"raw":raw,"name":stages[i],"changes":changes});
        for (key, compact) in [("ordered", false), ("compact", true)] {
            match view(raw, compact) {
                Ok(text) => entry[key] = json!(text),
                Err(error) => {
                    entry["error"] = json!(error);
                    entry[key] = json!(format!("Snapshot unavailable: {error}"));
                }
            }
        }
        out.push(entry);
        previous = Some(current);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn matching_counts_occurrences_and_does_not_guess_a_rewrite() {
        let old = ["p", "p", "q"].map(String::from);
        let new = ["p", "q", "r"].map(String::from);
        assert_eq!(
            compare(&old, &new, "Parsed"),
            [
                "Fact 2 matches Parsed fact 3",
                "Fact 3 is new or changed since Parsed",
                "Parsed fact 2 no longer appears unchanged"
            ]
        );
        assert_eq!(positions(&[], 2).len(), 1);
    }
}
