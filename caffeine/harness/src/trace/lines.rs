//! Recover line ownership from the successful choices in emission order.
//! Never assign a failed alternative by searching for matching text.
use serde_json::{Value, json};

pub(super) fn inserted(steps: &[Value], replay: usize, at: usize, text: &str) -> Vec<Value> {
    let producer = steps[replay]["depends_on"][0].as_u64().map(|i| i as usize);
    let mut offset = at;
    let mut lines = Vec::new();
    for part in text.split_inclusive(['\r', '\n']) {
        let start = offset + part.len() - part.trim_start().len();
        let end = offset + part.trim_end().len();
        if start < end {
            lines.push(json!({"line":lines.len(),"range":start..end,"producer":producer}));
        }
        offset += part.len();
    }
    if let Some(root) = producer {
        let mut cursor = lines.iter_mut();
        let body = &steps[root..replay];
        if let Some(guard) = body.iter().find(|s| chosen(s, "recursive_guard")) {
            conditional(body, guard, cursor);
        } else if let Some(arithmetic) = body.iter().find(|s| {
            s["parent"] == root && (chosen(s, "arithmetic") || chosen(s, "recursive_arithmetic"))
        }) {
            if text.trim_start().starts_with("else {") {
                cursor.next();
            }
            let emitted = if arithmetic["kind"] == "arithmetic" {
                body.iter()
                    .find(|s| s["parent"] == arithmetic["id"] && chosen(s, "arithmetic_replay"))
                    .and_then(|s| s["input"]["lines"].as_array())
            } else {
                arithmetic["output"]["lines"].as_array()
            };
            for _ in emitted.into_iter().flatten() {
                assign(cursor.next(), arithmetic);
            }
        } else if let Some(hints) = body
            .iter()
            .find(|s| s["parent"] == root && chosen(s, "hint_candidates"))
        {
            if text.trim_start().starts_with("else {") {
                cursor.next();
            }
            for id in hints["output"]["retained"].as_array().into_iter().flatten() {
                let Some(index) = id.as_u64() else { continue };
                let candidate = &hints["input"]["candidates"][index as usize];
                for _ in candidate["lines"].as_array().into_iter().flatten() {
                    if let Some(line) = cursor.next() {
                        line["choice"] = hints["id"].clone();
                        line["candidate"] = id.clone();
                    }
                }
            }
        }
    }
    lines
}

fn chosen(step: &Value, kind: &str) -> bool {
    step["kind"] == kind && step["outcome"] == "accepted"
}

fn assign(line: Option<&mut Value>, step: &Value) {
    if let Some(line) = line {
        line["choice"] = step["id"].clone();
    }
}

fn conditional(body: &[Value], guard: &Value, mut cursor: std::slice::IterMut<'_, Value>) {
    if guard["output"]["lines"].as_array().is_none() {
        return;
    }
    // The conditional emits a header, the positive body, then an
    // optional else header and negative body, then a closing brace.
    let arms: Vec<_> = body
        .iter()
        .filter(|s| s["parent"] == guard["id"] && s["kind"] == "recursive_arm")
        .collect();
    if arms.len() != 2 || arms.iter().any(|s| !s["output"]["lines"].is_array()) {
        return;
    }
    assign(cursor.next(), guard);
    for arm in arms.into_iter().filter(|s| chosen(s, "recursive_arm")) {
        if arm["input"]["arm"] == "else" {
            assign(cursor.next(), guard);
        }
        for _ in arm["output"]["lines"].as_array().into_iter().flatten() {
            assign(cursor.next(), arm);
        }
    }
    assign(cursor.next(), guard);
}
