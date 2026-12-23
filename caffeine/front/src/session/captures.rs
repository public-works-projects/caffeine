//! Keep the observed tree independent of annotations about the source.
//! An occurrence match describes continuity of text, never solver causality.
use super::parse;
use caffeine_discovery::snapshot;
use caffeine_kernel::close_cases;
use serde_json::{Value, json};
use std::collections::{BTreeMap, VecDeque};

fn presentation(raw: &str) -> Result<(String, bool), String> {
    if let Some(text) = snapshot::display_parametric(raw)? {
        return Ok((text, false));
    }
    Ok((view(raw)?, true))
}

fn view(raw: &str) -> Result<String, String> {
    snapshot::verify(raw)?;
    let text = snapshot::render(raw)?;
    let parsed = parse(&text)?;
    if parsed.snapshot.is_none() {
        return Err("The source reader did not preserve this snapshot".into());
    }
    let theorem = parsed.decls.last().ok_or("No snapshot theorem")?;
    close_cases(&parsed.decls, &theorem.name).map_err(|e| e.message)?;
    Ok(text)
}

struct Facts {
    keys: Vec<String>,
    names: BTreeMap<String, Vec<String>>,
}

impl Facts {
    fn read(raw: &str) -> Option<Self> {
        let mut roots: Vec<Value> = serde_json::from_str(raw).ok()?;
        if roots
            .last()
            .is_some_and(|entry| entry.get("datatypes").is_some())
        {
            roots.pop();
        }
        let mut names = BTreeMap::new();
        for (i, fact) in roots.iter().enumerate() {
            trace(fact, i + 1, &mut names);
        }
        let keys = roots.into_iter().map(|v| v.to_string()).collect();
        Some(Self { keys, names })
    }

    fn changes(&self, old: &Self, prior: &str) -> Vec<String> {
        let mut notes = compare(&old.keys, &self.keys, prior);
        for (name, places) in &self.names {
            if old.names.get(name) != Some(places) {
                notes.push(format!("{name} · {}", places.join(", ")));
            }
        }
        for name in old.names.keys() {
            if !self.names.contains_key(name) {
                notes.push(format!("{name} no longer appears in the formulas"));
            }
        }
        notes
    }
}

fn identifier(id: &Value) -> Option<String> {
    if let Some(n) = id.get("int").and_then(Value::as_u64) {
        return Some(format!("#{n}"));
    }
    let text = id.as_str()?;
    if text.starts_with(['#', '"']) || text.contains(char::is_control) {
        Some(format!("{text:?}"))
    } else {
        Some(text.into())
    }
}

// Report literal occurrences. The same spelling does not prove that the
// solver used a particular rule or that it generated a particular clause.
fn trace(node: &Value, index: usize, names: &mut BTreeMap<String, Vec<String>>) {
    let Some(children) = node.as_array() else {
        return;
    };
    match children.first().and_then(Value::as_str) {
        Some("forall" | "exists") if children.len() == 4 => {
            let meta = &children[3];
            if let Some(qid) = identifier(&meta["qid"]) {
                let count = meta["patterns"].as_array().map_or(0, Vec::len);
                names
                    .entry(format!("Quantifier {qid}"))
                    .or_default()
                    .push(format!("fact {index} (trigger groups · {count})"));
            }
            trace(&children[2], index, names);
        }
        Some("app") if children.len() == 5 => {
            if let Some(symbol) = children[1].as_str().filter(|s| s.contains('!')) {
                let locations = names.entry(format!("Symbol {symbol}")).or_default();
                let location = format!("fact {index}");
                if locations.last() != Some(&location) {
                    locations.push(location);
                }
            }
            if let Some(args) = children[4].as_array() {
                for arg in args {
                    trace(arg, index, names);
                }
            }
        }
        _ => {}
    }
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
    let mut previous: Option<Facts> = None;
    let mut out = vec![];
    for (i, raw) in assertions.iter().enumerate() {
        let mut entry = json!({"raw":raw,"name":stages[i]});
        let (current, aliases) = match presentation(raw) {
            Ok((text, copyable)) => {
                entry["copyable"] = json!(copyable);
                let aliases = if copyable {
                    snapshot::aliases(&text).unwrap_or_default()
                } else {
                    vec![
                        "This read-only view preserves solver sort annotations. Copy the source query to edit it."
                            .into(),
                    ]
                };
                entry["ordered"] = json!(text);
                (Facts::read(raw), aliases)
            }
            Err(error) => {
                entry["error"] = json!(error);
                entry["ordered_error"] = json!(error);
                entry["copyable"] = json!(false);
                entry["ordered"] = json!(format!("Snapshot unavailable: {error}"));
                (None, Vec::new())
            }
        };
        let mut changes = match (&previous, &current) {
            (None, Some(now)) if i == 0 => positions(origins, now.keys.len()),
            (Some(old), Some(now)) => now.changes(old, stages[i - 1]),
            _ => vec!["Cannot compare these captures.".into()],
        };
        changes.extend(aliases);
        entry["changes"] = json!(changes);
        out.push(entry);
        previous = current;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_broken_capture_does_not_hide_its_neighbors() {
        let rows = snapshots(&["[]".into(), "bad json".into(), "[]".into()], &[]).unwrap();
        assert!(rows[0]["error"].is_null());
        assert!(rows[1]["error"].is_string());
        assert!(rows[2]["error"].is_null());
        assert!(
            rows[2]["changes"][0]
                .as_str()
                .unwrap()
                .contains("Cannot compare")
        );
    }

    #[test]
    fn metadata_preserves_numeric_and_text_id_distinctions() {
        assert_eq!(identifier(&json!({"int":17})).unwrap(), "#17");
        assert_eq!(identifier(&json!("#17")).unwrap(), r##""#17""##);
        assert_ne!(identifier(&json!("#17")), identifier(&json!(r##""#17""##)));
        assert!(!identifier(&json!("a\nb")).unwrap().contains('\n'));
        let rows = snapshots(&["[]".into(), "[1]".into(), "[]".into()], &[]).unwrap();
        assert!(
            rows[2]["changes"][0]
                .as_str()
                .unwrap()
                .contains("Cannot compare")
        );
    }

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

    #[test]
    fn datatype_header_is_outside_the_assertion_list() {
        let fact = json!(["app", "true", 256, "Bool", []]);
        let raw = json!([fact, {"datatypes": []}]);
        assert_eq!(
            Facts::read(&raw.to_string()).unwrap().keys,
            [fact.to_string()]
        );
    }
}
