//! Untrusted discovery. A single goal with an incoming scope is the
//! unit of search. Only the document adapter chooses the edit.
mod find;
mod query;

use crate::Observation;
use crate::trace::Trace;
use caffeine_view::inspection::{self, Formula, Prefix, Word};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::ops::Range;

struct Task<'p, 'a> {
    source: &'p str,
    scope: &'p Prefix<'a>,
    facts: &'p [Known<'a>],
    /// The outer condition, where the proof does not suppose it yet.
    opening: Option<&'p Formula<'a, Word<'a>>>,
    goal: &'p Formula<'a, Word<'a>>,
    goal_span: Range<usize>,
}

/// Something that holds at the goal, and where the page says it.
struct Known<'a> {
    formula: Formula<'a, Word<'a>>,
    span: Range<usize>,
    origin: &'static str,
    /// The text at `span` is a line that says just this.
    written: bool,
}

/// As with suggest_source, checked and diagnostic refer to the submission.
/// A non-null proposal is the complete document with the first open proof
/// finished. A fresh replay has checked that proof and all above it.
pub fn suggest_source(
    source: &str,
    mut solve: impl FnMut(String) -> Result<Observation, String>,
) -> String {
    let trace = Trace::default();
    let check = trace.start("check", json!({"bytes":source.len()}));
    let (mut submitted, prefix) = inspection::inspect(source);
    check.finish(submitted["status"].as_str().unwrap(), Value::Null);
    if let Some(at) = submitted["error"]["span"]["start"].as_u64() {
        let left = source[..at as usize]
            .replace("\r\n", "\n")
            .replace('\r', "\n");
        submitted["error"]["line"] = json!(left.matches('\n').count() + 1);
        submitted["error"]["column"] = json!(left.rsplit('\n').next().unwrap().chars().count() + 1);
    }
    let mut reply = json!({
        "checker":"caffeine","can_suggest":submitted["can_suggest"],"checked":submitted["checked"],"status":submitted["status"],
        "diagnostic":submitted["error"],"proposal":null,"edit":null,"lines":[],
        "solver_failed":false,"error":submitted["offer_error"]["message"],
        "offer_error":submitted["offer_error"],"cases":[]
    });
    if let Some(prefix) = prefix {
        let mut failed = false;
        let page = json!({"theorem":prefix.target.name,"name":"Direct","events":[],"lines":[],
            "unused_allows":null, "not_offered":prefix.not_offered, "allows":submitted["scope"]["allows"],
            "source_range":submitted["scope"]["span"]});
        trace.case(Some(0));
        let mut solve = |script| solve(script).inspect_err(|_| failed = true);
        let mut asker = find::Asker::new(source, &prefix, page.clone(), &trace, &mut solve);
        let found = find::find(&mut asker);
        let mut pages = asker.pages;
        if pages.is_empty() {
            pages.push(page);
        }
        match found {
            Ok(found) => propose(source, &prefix, found, &trace, &mut pages, &mut reply),
            Err(error) => reply["error"] = json!(error),
        }
        reply["solver_failed"] = json!(failed);
        reply["cases"] = Value::Array(pages);
    }
    if let Some(why) = submitted["beyond"].as_str()
        && submitted["status"] == "open"
    {
        reply["error"] = json!(format!(
            "This file {why}. The finder does not know that yet, so it writes nothing here."
        ));
    }
    trace.attach(&mut reply);
    reply.to_string()
}

fn propose(
    source: &str,
    prefix: &Prefix,
    found: find::Found,
    trace: &Trace,
    pages: &mut [Value],
    reply: &mut Value,
) {
    trace.edit(found.start, &found.text, Some(found.start), found.replay);
    let texts: Vec<_> = found
        .lines
        .iter()
        .map(|line| line["text"].clone())
        .collect();
    let unused = unused_allows(source, prefix, &found.offers);
    for page in pages {
        page["lines"] = json!(texts);
        page["unused_allows"] = unused.clone();
    }
    reply["lines"] = Value::Array(found.lines);
    reply["edit"] = json!({"start":found.start,"end":found.end,"text":found.text});
    reply["explained"] = json!(found.explained);
    reply["proposal"] = json!(found.proposal);
}

// Count the citations on the page and those in the final replayed edit.
// Requested instances and applications discarded by the backward slice do
// not count as uses.
fn unused_allows(source: &str, prefix: &Prefix, offers: &BTreeSet<usize>) -> Value {
    let mut used = prefix.body.rules();
    used.extend(offers.iter().map(|&id| prefix.rules[id].name));
    let mut line = 1;
    let mut last = 0;
    let mut unused = vec![];
    for (name, span) in &prefix.allows {
        if !used.contains(name) {
            line += source[last..span.start]
                .replace("\r\n", "\n")
                .matches(['\r', '\n'])
                .count();
            last = span.start;
            unused.push(json!({"line":line, "name":name}));
        }
    }
    Value::Array(unused)
}
