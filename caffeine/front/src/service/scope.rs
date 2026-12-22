use crate::parser;
use caffeine_kernel::{FactOrigin, ProgramPoint, VisibleFact, proof_scope, syntax::Error};
use serde_json::{Value, json};
use std::ops::Range;

/// Inspect the proof state at a zero-based UTF-8 byte offset in the submitted source.
pub fn scope_source(source: &str, offset: usize) -> String {
    match inspect(source, offset) {
        Ok(Some(scope)) => scope,
        Ok(None) => json!({"status": "outside"}),
        Err(error) => json!({"status": "unavailable", "error": error}),
    }
    .to_string()
}

fn inspect(source: &str, offset: usize) -> Result<Option<Value>, String> {
    if !source.is_char_boundary(offset) {
        return Err(format!(
            "Byte offset {offset} is outside the source or splits a UTF-8 character."
        ));
    }
    let doc = parser::parse(source).map_err(location)?;
    let Some(point) = doc.point_at(offset) else {
        return Ok(None);
    };
    let scope = proof_scope(
        &doc.decls,
        &point.theorem,
        ProgramPoint {
            path: &point.path,
            lines: point.lines,
            after_split: point.after_split,
            closed: point.closed,
        },
    )
    .map_err(location)?;
    let facts = scope
        .facts
        .into_iter()
        .map(|fact| fact_json(&doc, &point.theorem, &point.path, fact))
        .collect::<Vec<_>>();
    let goals = scope
        .goals
        .into_iter()
        .enumerate()
        .map(|(i, text)| match (i, scope.check) {
            (0, Some(index)) => json!({"kind":"statement","text":text,"check_index":index}),
            _ => json!({"kind":"goal","text":text}),
        })
        .collect::<Vec<_>>();
    let allows = point
        .allows
        .into_iter()
        .map(|(name, span)| json!({"name": name, "span": range(span)}))
        .collect::<Vec<_>>();
    Ok(Some(json!({
        "status": "scope", "spec": point.theorem, "path": scope.path,
        "span": range(point.span), "scope_span": range(point.scope_span),
        "facts": facts, "goals": goals, "allows": allows,
        "error": scope.error,
    })))
}

fn fact_json(doc: &parser::Document, theorem: &str, path: &[usize], fact: VisibleFact) -> Value {
    let span = match fact.origin {
        FactOrigin::Premise => fact
            .label
            .as_deref()
            .and_then(|label| doc.premise_span(theorem, label)),
        FactOrigin::Induction => doc.arm_span(theorem, path),
        FactOrigin::Line(index) => doc.step_span(theorem, path, index),
        FactOrigin::Prefix(index) => doc.step_span(theorem, &[], index),
        FactOrigin::Guard(index) => doc.guard_span(theorem, index),
    };
    json!({
        "kind": fact.kind, "label": fact.label.filter(|name| !name.starts_with("$fact.")),
        "text": fact.text, "span": span.map(range), "local_to_goal": fact.local_to_goal,
    })
}

fn range(span: Range<usize>) -> Value {
    json!({"start": span.start, "end": span.end})
}

fn location(error: Error) -> String {
    format!("{}:{}: {}", error.pos.line, error.pos.column, error.message)
}
