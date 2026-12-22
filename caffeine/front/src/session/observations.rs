//! Reports explain recorded events. Only hints.rs may propose edits.
use caffeine_discovery::SExpr;

fn atom<'a>(node: &SExpr<'a>) -> Option<&'a str> {
    let raw = node.atom()?;
    let text = raw
        .strip_prefix('|')
        .and_then(|s| s.strip_suffix('|'))
        .unwrap_or(raw);
    (!text.is_empty()
        && text
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '!')))
    .then_some(text)
}

fn term(node: &SExpr<'_>) -> Option<String> {
    if let Some(name) = atom(node) {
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
        ("=" | "<" | "<=" | ">" | ">=", [a, b]) => Some(format!("({a} {op} {b})")),
        ("+" | "*" | "or" | "and", [_, _, ..]) => {
            Some(format!("({})", terms.join(&format!(" {op} "))))
        }
        ("let" | "forall" | "exists" | "!" | "as" | "_", _) => None,
        _ => Some(format!("{}({})", atom(symbol)?, terms.join(", "))),
    }
}

fn decode(raw: &str) -> Option<(&str, SExpr<'_>)> {
    let (kind, data) = raw.split_once(' ')?;
    if kind.is_empty() || !kind.bytes().all(|c| c.is_ascii_lowercase() || c == b'_') {
        return None;
    }
    let event = SExpr::parse(data).ok()?;
    event.list()?;
    Some((kind, event))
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
                atom(binder)?,
                term(value)?
            ))
        }
        (_, [_, ..]) => {
            let label = match kind {
                "queued" => "Queued",
                "requested" => "Requested",
                "satisfied" => "Already satisfied",
                "simplified_true" => "Simplified to true",
                "deferred" => "Deferred",
                "vetoed" => "Vetoed",
                "inconsistent" => return Some("Skipped · inconsistent context".into()),
                _ => return None,
            };
            Some(format!("{label} · {}", term(event)?))
        }
        _ => None,
    }
}

// Retain one slot per raw event, including events with unprintable binding terms.
pub(super) fn render(events: &[String]) -> (Vec<Option<&str>>, Vec<String>) {
    events
        .iter()
        .map(|raw| {
            let event = decode(raw);
            let kind = event.as_ref().map(|(kind, _)| *kind);
            let text = event
                .and_then(|(kind, data)| describe(kind, &data))
                .unwrap_or_else(|| {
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
