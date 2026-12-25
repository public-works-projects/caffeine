//! Reports explain recorded events. They confer no proof authority.

use crate::SExpr;
use serde_json::Value;

mod typed;

pub(crate) fn source_term(name: &str) -> &str {
    match name {
        "$caffeine.user.div" => "div",
        "$caffeine.user.mod" => "mod",
        "$caffeine.user.to_real" => "to_real",
        "$caffeine.user.to_int" => "to_int",
        "$caffeine.user.is_int" => "is_int",
        _ => crate::words::word_surface_alias(name).unwrap_or(name),
    }
}

pub(super) fn roots(data: &Value) -> Option<&[Value]> {
    let roots = data.as_array()?.as_slice();
    match roots.split_last() {
        Some((last, terms)) if last.is_object() => Some(terms),
        _ => Some(roots),
    }
}

fn atom<'a>(node: &SExpr<'a>) -> Option<&'a str> {
    read_atom(node, |name| name)
}

fn term_atom<'a>(node: &SExpr<'a>) -> Option<&'a str> {
    read_atom(node, source_term)
}

fn read_atom<'a>(node: &SExpr<'a>, resolve: impl FnOnce(&'a str) -> &'a str) -> Option<&'a str> {
    let raw = node.atom()?;
    let name = raw
        .strip_prefix('|')
        .and_then(|s| s.strip_suffix('|'))
        .unwrap_or(raw);
    let text = resolve(name);
    (!text.is_empty()
        && text
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '!')))
    .then_some(text)
}

fn term(node: &SExpr<'_>) -> Option<String> {
    if let Some(name) = term_atom(node) {
        return Some(name.to_owned());
    }
    let (symbol, args) = node.list()?.split_first()?;
    let terms = args.iter().map(term).collect::<Option<Vec<_>>>()?;
    let op = symbol.atom()?;
    match (op, terms.as_slice()) {
        ("-", [n]) if n.bytes().all(|b| b.is_ascii_digit()) => Some(format!("-{n}")),
        ("not", [p]) => Some(format!("not ({p})")),
        ("ite", [c, a, b]) => Some(format!("(if {c} then {a} else {b})")),
        ("=>", [a, b]) => Some(format!("({a} implies {b})")),
        ("to_real", [n]) => Some(format!("toReal({n})")),
        ("to_int", [x]) => Some(format!("floorToInt({x})")),
        ("is_int", [x]) => Some(format!("isInt({x})")),
        ("/", [a, b]) => Some(format!("divReal({a}, {b})")),
        ("div", [a, b]) => Some(format!("divEuclid({a}, {b})")),
        ("mod", [a, b]) => Some(format!("remEuclid({a}, {b})")),
        ("=" | "<" | "<=" | ">" | ">=", [a, b]) => Some(format!("({a} {op} {b})")),
        ("+" | "*" | "or" | "and", [_, _, ..]) => {
            Some(format!("({})", terms.join(&format!(" {op} "))))
        }
        ("let" | "forall" | "exists" | "!" | "as" | "_", _) => None,
        _ => Some(format!("{}({})", term_atom(symbol)?, terms.join(", "))),
    }
}

fn envelope(raw: &str) -> Option<(&str, &str)> {
    let (kind, data) = raw.split_once(' ')?;
    if kind.is_empty() || !kind.bytes().all(|c| c.is_ascii_lowercase() || c == b'_') {
        return None;
    }
    Some((kind, data))
}

fn decode(raw: &str) -> Option<(&str, SExpr<'_>)> {
    let (kind, data) = envelope(raw)?;
    let event = SExpr::parse(data).ok()?;
    event.list()?;
    Some((kind, event))
}

fn typed_event(raw: &str) -> Option<(&str, Value)> {
    let (kind, data) = envelope(raw)?;
    if !data.trim_start().starts_with('{') {
        return None;
    }
    Some((kind, serde_json::from_str(data).ok()?))
}

#[cfg(test)]
// Keep raw event indices even for unknown typed kinds or unsupported tree shapes.
pub(super) fn typed_events(events: &[String]) -> Vec<Value> {
    events
        .iter()
        .enumerate()
        .filter_map(|(index, raw)| {
            let (kind, mut data) = typed_event(raw)?;
            if kind == "arithmetic" {
                typed::display_fields(&mut data);
            }
            Some(serde_json::json!({"index": index, "kind": kind, "data": data}))
        })
        .collect()
}

pub(crate) fn queue_label(kind: &str) -> Option<&'static str> {
    Some(match kind {
        "queued" => "Queued",
        "requested" => "Requested",
        "satisfied" => "Already satisfied",
        "simplified_true" => "Simplified to true",
        "deferred" => "Deferred",
        "vetoed" => "Vetoed",
        "inconsistent" => "Skipped · inconsistent context",
        _ => return None,
    })
}

fn describe(kind: &str, event: &SExpr<'_>) -> Option<String> {
    let parts = event.list()?;
    match (kind, parts) {
        ("truncated", _) => Some("Observation limit reached. The trace is incomplete.".into()),
        ("batch", [why, n, a, d, r]) => {
            let [why, n, a, d, r] = [atom(why)?, atom(n)?, atom(a)?, atom(d)?, atom(r)?];
            let reason = why.replace('_', " ");
            Some(format!(
                "Queue {reason} · {n} total · {a} attempted · {d} deferred · {r} remaining"
            ))
        }
        ("der" | "skolem", [name, binder, value]) => {
            let action = if kind == "der" {
                "Equality elimination"
            } else {
                "Skolem witness"
            };
            Some(format!(
                "{action} · {} · {} ↦ {}",
                atom(name)?,
                term_atom(binder)?,
                term(value)?
            ))
        }
        ("inconsistent", [_, ..]) => Some(queue_label(kind)?.into()),
        (_, [name, args @ ..]) => {
            let terms = args.iter().map(term).collect::<Option<Vec<_>>>()?;
            Some(format!(
                "{} · {}({})",
                queue_label(kind)?,
                atom(name)?,
                terms.join(", ")
            ))
        }
        _ => None,
    }
}

// Retain one slot per raw event, including events with unprintable binding terms.
pub(crate) fn render(events: &[String]) -> (Vec<Option<&str>>, Vec<String>) {
    events
        .iter()
        .map(|raw| {
            let (kind, text) = if let Some((kind, data)) = typed_event(raw) {
                (Some(kind), typed::describe(kind, &data))
            } else if let Some((kind, data)) = decode(raw) {
                (Some(kind), describe(kind, &data))
            } else {
                (None, None)
            };
            let text = text.unwrap_or_else(|| {
                "Event unavailable in Caffeine notation. See the raw JSON trace.".into()
            });
            (kind, text)
        })
        .unzip()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kinds_stay_aligned_when_a_description_is_unavailable() {
        let events = [
            "der (h x v)",
            "skolem (ih x |invalid name|)",
            "bad",
            "queued (step a)",
            "batch (complete 1 1 0 0)",
            "future (new)",
            "truncated (observation_limit)",
        ]
        .map(str::to_string);
        let (kinds, descriptions) = render(&events);
        assert_eq!(
            kinds,
            [
                Some("der"),
                Some("skolem"),
                None,
                Some("queued"),
                Some("batch"),
                Some("future"),
                Some("truncated")
            ]
        );
        assert_eq!(descriptions.len(), events.len());
        assert!(descriptions[1].starts_with("Event unavailable"));
        assert_eq!(descriptions[3], "Queued · step(a)");
    }

    #[test]
    fn distinguish_a_request_from_an_edit() {
        let describe = |raw| decode(raw).and_then(|(kind, data)| super::describe(kind, &data));
        assert_eq!(
            describe("requested (step (f a))").unwrap(),
            "Requested · step(f(a))"
        );
        assert_eq!(
            describe("der (|h| x v)").unwrap(),
            "Equality elimination · h · x ↦ v"
        );
        assert!(describe("requested (step a)\nclose").is_none());
        assert!(describe("skolem (ih x |invalid name|)").is_none());
        assert_eq!(
            describe("queued (|α| (+ x (* (- 1) y)))").unwrap(),
            "Queued · α((x + (-1 * y)))"
        );
    }
}
