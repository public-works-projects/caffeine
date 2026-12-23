//! R-WD-01. Symmetric statement advice is an opt-in editor operation.
//! It has no channel back into proof replay or solver assumptions.
mod analysis;

use crate::parser::{self, Sites};
use caffeine_kernel::syntax::{Error, Pos};
use serde_json::{Value, json};
use std::ops::Range;

struct Finding {
    name: String,
    pos: Pos,
    status: &'static str,
    reason: String,
    dependencies: Vec<Pos>,
}

/// Return advisory results for division in named statements and definitions.
/// All spans are zero-based half-open UTF-8 byte ranges. A missing report or
/// a resource limit gives no assurance about a declaration. Every warning
/// is inconclusive. This analysis does not produce counterexamples.
pub fn definedness_source(source: &str) -> String {
    match inspect(source) {
        Ok(reply) => reply,
        Err(error) => json!({
            "status":"unavailable",
            "error": error.message,
            "error_span":parser::token_range(source, error.pos).map(range),
        }),
    }
    .to_string()
}

fn inspect(source: &str) -> Result<Value, Error> {
    let mut sites = Sites::default();
    let doc = parser::statements(source, &mut sites)?;
    if doc.snapshot.is_some() {
        return Ok(
            json!({"status":"not-checked", "reason":"Raw solver captures use native division semantics."}),
        );
    }
    caffeine_kernel::validate_statements(&doc.decls)?;
    let mut findings = analysis::analyze(&doc.decls);
    findings.sort_by_key(|f| (f.pos.line, f.pos.column));
    let mut available = 8192usize;
    let mut rows = Vec::new();
    for f in findings {
        let Some(row) = report(f, &sites, &mut available) else {
            return Ok(
                json!({"status":"not-checked", "reason":"The advice exceeded its reporting limit or lacked a source range."}),
            );
        };
        rows.push(row);
    }
    Ok(json!({"status":"advice", "findings":rows}))
}

fn report(f: Finding, sites: &Sites, available: &mut usize) -> Option<Value> {
    let mut locations = Vec::new();
    for origin in std::iter::once(f.pos).chain(f.dependencies) {
        let span = sites.statement(origin)?;
        *available = available.checked_sub(1)?;
        let mut calls = Vec::new();
        for division in sites.divisions(span.clone()) {
            *available = available.checked_sub(1)?;
            calls.push(range(division));
        }
        locations.push(json!({"span":range(span),"divisions":calls}));
    }
    let assessment = match f.status {
        "warning" => "inconclusive",
        "guarded" | "decisive" => "sufficient",
        _ => "not-checked",
    };
    Some(
        json!({"name":f.name,"status":f.status,"assessment":assessment,"reason":f.reason,"locations":locations}),
    )
}

fn range(span: Range<usize>) -> Value {
    json!({"start":span.start,"end":span.end})
}
