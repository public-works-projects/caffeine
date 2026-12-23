use crate::parser;
use caffeine_kernel::{
    FactOrigin, ProgramPoint, VisibleFact, proof_scope,
    syntax::{Error, Pos},
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, ops::Range};

/// Inspect the proof state at a zero-based UTF-8 byte offset in the submitted source.
pub fn scope_source(source: &str, offset: usize) -> String {
    if !source.is_char_boundary(offset) {
        return json!({
            "status": "unavailable",
            "error": format!("Byte offset {offset} is outside the source or splits a UTF-8 character."),
            "error_span": null,
        }).to_string();
    }
    match inspect(source, offset) {
        Ok(Some(scope)) => scope,
        Ok(None) => json!({"status": "outside", "error_span": null}),
        Err(error) => json!({
            "status": "unavailable",
            "error_span": parser::token_range(source, error.pos).map(range),
            "error": location(error)
        }),
    }
    .to_string()
}

fn inspect(source: &str, offset: usize) -> Result<Option<Value>, Error> {
    let doc = parser::parse(source)?;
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
    )?;
    let bindings = bindings_json(source, &doc, &point, &scope);
    let facts = facts_json(source, &doc, &point, scope.facts);
    let decreases = scope.decreases.into_iter().filter_map(|goal| {
        let use_span = stopped(source, &doc, goal.pos)?;
        (use_span.start <= offset).then(
            || json!({"kind":"decrease","text":goal.text,"span":range(use_span),"arm":goal.arm}),
        )
    });
    let result_goals =
        scope
            .goals
            .into_iter()
            .enumerate()
            .map(|(i, text)| match (i, scope.check) {
                (0, Some(index)) => json!({"kind":"statement","text":text,"check_index":index}),
                _ => json!({"kind":"goal","text":text}),
            });
    let goals = decreases.chain(result_goals).collect::<Vec<_>>();
    let allows = point
        .allows
        .into_iter()
        .map(|(name, span)| json!({"name": name, "span": range(span)}))
        .collect::<Vec<_>>();
    Ok(Some(json!({
        "status": "scope", "spec": point.theorem, "path": scope.path,
        "span": range(point.span), "scope_span": range(point.scope_span),
        "bindings": bindings, "facts": facts, "goals": goals, "allows": allows,
        "error": scope.error,
        "error_span": scope.error_pos.and_then(|pos| stopped(source, &doc, pos)).map(range),
    })))
}

// Report the stopped statement even when the cursor is in another block.
// Headers and structural errors can instead identify a single token.
fn stopped(source: &str, doc: &parser::Document, pos: Pos) -> Option<Range<usize>> {
    let token = parser::token_range(source, pos)?;
    let span = doc
        .point_at(token.start)
        .map(|p| p.span)
        .filter(|s| !s.is_empty())
        .unwrap_or(token);
    Some(span)
}

fn bindings_json(
    source: &str,
    doc: &parser::Document,
    point: &parser::SourcePoint,
    scope: &caffeine_kernel::ProofScope,
) -> Vec<Value> {
    // A rejected use can repeat a visible name. Only a successful application
    // can supply a new witness span, even if the cursor is past the failure.
    let uses = scope
        .facts
        .iter()
        .filter(|fact| fact.kind == "use")
        .filter_map(|fact| {
            let (path, index) = match fact.origin {
                FactOrigin::Line(i) => (point.path.as_slice(), i),
                FactOrigin::Prefix(i) => (&[][..], i),
                _ => return None,
            };
            Some(doc.step_span(&point.theorem, path, index)?.start)
        });
    let mut spans = doc.binding_spans(source, point, uses);
    let mut bindings: Vec<_> = scope
        .bindings
        .iter()
        .map(|(name, sort)| (name, sort, spans.remove(name.as_str())))
        .collect();
    bindings.sort_by_key(|(_, _, span)| span.as_ref().map_or(usize::MAX, |s| s.start));
    bindings
        .into_iter()
        .map(|(name, sort, span)| json!({"name": name, "sort": sort, "span": span.map(range)}))
        .collect()
}

fn facts_json(
    source: &str,
    doc: &parser::Document,
    point: &parser::SourcePoint,
    facts: Vec<VisibleFact>,
) -> Vec<Value> {
    let mut licenses: BTreeMap<_, _> = facts
        .iter()
        .filter_map(|fact| fact.licensed_by)
        .map(|pos| ((pos.line, pos.column), None))
        .collect();
    // Resolve all positions in one pass even when many calls reuse a statement.
    if !licenses.is_empty() {
        for token in parser::tokenize(source) {
            if token.text == "close"
                && let Some(span) = licenses.get_mut(&(token.line + 1, token.column + 1))
            {
                *span = doc
                    .point_at(token.start)
                    .map(|point| point.span)
                    .filter(|span| span.start == token.start && !span.is_empty());
            }
        }
    }
    facts
        .into_iter()
        .map(|fact| {
            let license = fact
                .licensed_by
                .and_then(|pos| licenses.get(&(pos.line, pos.column)))
                .cloned()
                .flatten();
            fact_json(source, doc, &point.theorem, &point.path, fact, license)
        })
        .collect()
}

fn fact_json(
    source: &str,
    doc: &parser::Document,
    theorem: &str,
    path: &[usize],
    fact: VisibleFact,
    license: Option<Range<usize>>,
) -> Value {
    let span = match fact.origin {
        FactOrigin::Premise => fact
            .label
            .as_deref()
            .and_then(|label| doc.premise_span(theorem, label)),
        FactOrigin::Induction => doc.arm_span(theorem, path),
        FactOrigin::Line(index) => doc.step_span(theorem, path, index),
        FactOrigin::Prefix(index) => doc.step_span(theorem, &[], index),
        FactOrigin::Guard(index) => guard_span(doc, theorem, path, index),
    };
    let mut row = json!({
        "kind": fact.kind, "label": fact.label.filter(|name| !name.starts_with("$fact.")),
        "text": fact.text, "span": span.clone().map(range), "local_to_goal": fact.local_to_goal,
    });
    // A definition call may elaborate to a clause with different arguments.
    // Keep its authored head and operands separate from the checked formula.
    if fact.kind == "use" {
        row["licensed_by"] = json!(license.map(range));
        if let Some((name, args)) = span.and_then(|s| doc.use_site(s.start)) {
            row["use_name"] = json!(name);
            row["arguments"] = args.iter().map(|arg| json!(&source[arg.clone()])).collect();
        }
    }
    row
}

fn range(span: Range<usize>) -> Value {
    json!({"start": span.start, "end": span.end})
}

fn location(error: Error) -> String {
    format!("{}:{}: {}", error.pos.line, error.pos.column, error.message)
}

fn guard_span(
    doc: &parser::Document,
    theorem: &str,
    path: &[usize],
    index: usize,
) -> Option<Range<usize>> {
    use caffeine_kernel::syntax::{BranchTest, DeclKind, ProofKind};
    let decl = doc.decls.iter().find(|d| d.name == theorem)?;
    if let DeclKind::Theorem { proof, .. } = &decl.kind
        && matches!(
            proof.body().kind,
            ProofKind::Guarded {
                test: BranchTest::Match { .. },
                ..
            }
        )
    {
        return if index == 0 {
            doc.arm_span(theorem, path)
        } else {
            doc.guard_span(theorem, 0)
        };
    }
    doc.guard_span(theorem, index)
}
