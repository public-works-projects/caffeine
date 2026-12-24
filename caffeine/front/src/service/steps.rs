//! Untrusted Steps discovery. A single goal with an incoming scope is the
//! unit of search. Only the document adapter chooses the opening and edit.
mod query;
mod write;

use crate::{session, trace::Trace};
use caffeine_discovery::Observation;
use caffeine_steps::inspection::{self, Formula, Prefix, Term};
use serde_json::{Value, json};
use write::Line;

struct Task<'p, 'a> {
    source: &'p str,
    scope: &'p Prefix<'a>,
    facts: &'p [Formula<'a>],
    opening: Option<&'p Formula<'a>>,
    goal: &'p Formula<'a>,
}

/// As with suggest_source, checked and diagnostic refer to the submission.
/// A non-null proposal is a complete document checked in a fresh replay.
pub fn suggest_steps_source(
    source: &str,
    mut solve: impl FnMut(String) -> Result<Observation, String>,
) -> String {
    let trace = Trace::default();
    let check = trace.start("steps_check", json!({"bytes":source.len()}));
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
        "checker":"steps","can_suggest":submitted["can_suggest"],"checked":submitted["checked"],"status":submitted["status"],
        "diagnostic":submitted["error"],"proposal":null,"edit":null,"lines":[],
        "solver_failed":false,"error":submitted["offer_error"]["message"],
        "offer_error":submitted["offer_error"],"cases":[]
    });
    if let Some(prefix) = prefix {
        let mut failed = false;
        let mut page = json!({"theorem":prefix.target.name,"name":"Direct","events":[],"lines":[],
            "unused_allows":null, "not_offered":prefix.not_offered, "allows":submitted["scope"]["allows"],
            "source_range":submitted["scope"]["span"]});
        trace.case(Some(0));
        if let Err(error) = complete(
            source,
            &prefix,
            &mut page,
            &trace,
            &mut reply,
            &mut |script| solve(script).inspect_err(|_| failed = true),
        ) {
            reply["error"] = json!(error);
        }
        reply["solver_failed"] = json!(failed);
        reply["cases"] = json!([page]);
    }
    trace.attach(&mut reply);
    reply.to_string()
}

fn complete(
    source: &str,
    prefix: &Prefix,
    page: &mut Value,
    trace: &Trace,
    reply: &mut Value,
    solve: &mut dyn FnMut(String) -> Result<Observation, String>,
) -> Result<(), String> {
    let opening = match &prefix.target.statement {
        Formula::Implies(h, _)
            if prefix.facts.is_empty() && prefix.target.statement.lem_pivot().is_none() =>
        {
            Some(h.as_ref())
        }
        _ => None,
    };
    let task = Task {
        source,
        scope: prefix,
        facts: &prefix.facts,
        opening,
        goal: prefix.target.goal(),
    };
    let mut lines = search(&task, page, trace, solve)?;
    if let Some(h) = opening {
        lines.insert(0, Line::framing("assume", h.to_string()));
    }
    if prefix.needs_close {
        lines.push(Line::framing("close", task.goal.to_string()));
    }
    let at = prefix.insert;
    let text = insertion(source, at, &lines, prefix.needs_close)?;
    let mut proposal = source.to_owned();
    proposal.insert_str(at, &text);
    let step = trace.start("steps_replay", json!({"bytes":proposal.len()}));
    let replay = step.id();
    let checked: Value = serde_json::from_str(&caffeine_steps::check_source(&proposal, at))
        .map_err(|e| e.to_string())?;
    if checked["checked"] != true {
        step.finish("rejected", json!({"status":checked["status"]}));
        return Err("The complete edited document did not pass Steps replay".into());
    }
    step.finish("checked", json!({"spec":prefix.target.name}));
    trace.edit(at, &text, Some(at), replay);
    page["unused_allows"] = unused_allows(source, prefix, &lines);
    page["lines"] = json!(lines.iter().map(|line| &line.text).collect::<Vec<_>>());
    reply["lines"] = Value::Array(lines.iter().map(Line::report).collect());
    reply["edit"] = json!({"start":at,"end":at,"text":text});
    reply["proposal"] = json!(proposal);
    Ok(())
}

// Count only citations in the final replayed edit. Requested instances
// and applications discarded by the backward slice do not count as uses.
fn unused_allows(source: &str, prefix: &Prefix, lines: &[Line]) -> Value {
    let used: std::collections::BTreeSet<_> = lines
        .iter()
        .filter_map(|l| l.offer)
        .map(|id| prefix.rules[id].name)
        .collect();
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

fn search(
    task: &Task,
    page: &mut Value,
    trace: &Trace,
    solve: &mut dyn FnMut(String) -> Result<Observation, String>,
) -> Result<Vec<Line>, String> {
    let step = trace.start("steps_query", json!({"goal":task.goal.to_string()}));
    let names = query::Names::new(task.scope);
    let script = names.script(task, page);
    page["goal"] = json!(task.goal.to_string());
    page["facts"] = json!(
        task.opening
            .into_iter()
            .flat_map(Formula::parts)
            .map(ToString::to_string)
            .chain(task.facts.iter().map(ToString::to_string))
            .collect::<Vec<_>>()
    );
    step.finish("ok", json!({"bytes":script.len()}));
    let obs = session::call_solver(script, page, solve, trace)?;
    observations(task, &names, &obs.events, page);
    let step = trace.start("steps_writer", json!({"events":obs.events.len()}));
    let lines = match write::plan(task, &names, &obs.events, trace) {
        Ok(lines) => lines,
        Err(why) => {
            step.finish("open", json!({"reason":why}));
            return Err(why);
        }
    };
    step.finish("derived", json!({"applications":lines.len()}));
    Ok(lines)
}

fn observations<'a>(
    task: &Task<'_, 'a>,
    names: &query::Names<'a>,
    events: &[String],
    page: &mut Value,
) {
    let (kinds, mut descriptions) = session::render_events(events);
    for (i, event) in events.iter().enumerate() {
        if let Some(label) = kinds[i].and_then(session::queue_label)
            && let Some((id, args)) = names.binding(task.scope, event)
        {
            let term = Term {
                name: task.scope.rules[id].name,
                args: Some(args),
            };
            descriptions[i] = format!("{label} · {term}");
        }
    }
    page["event_kinds"] = json!(kinds);
    page["observations"] = json!(descriptions);
    page["events"] = json!(events);
}

fn insertion(
    source: &str,
    at: usize,
    lines: &[Line],
    before_brace: bool,
) -> Result<String, String> {
    let newline = if source.contains("\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let left = source[..at].rsplit(['\r', '\n']).next().unwrap();
    let base = if left.trim().is_empty() { left } else { "" };
    let extra = if before_brace { "    " } else { "" };
    let mut text = String::new();
    if before_brace && !left.trim().is_empty() {
        text.push_str(newline);
    }
    for (i, line) in lines.iter().enumerate() {
        if i != 0 {
            text.push_str(base);
        }
        text.push_str(extra);
        text.push_str(&line.text);
        text.push_str(newline);
        if source.len() + text.len() + base.len() > caffeine_steps::MAX_SOURCE_BYTES {
            return Err("Proposed proof exceeds the Steps source limit".into());
        }
    }
    text.push_str(base);
    Ok(text)
}
