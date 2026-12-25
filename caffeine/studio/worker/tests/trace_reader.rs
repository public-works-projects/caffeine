//! The interface's reader of the record of a run, built here because the
//! interface itself builds only for the browser. The reader is the
//! interface's own file.

#[allow(dead_code)]
#[path = "../../ui/src/focus.rs"]
mod focus;
#[allow(dead_code)]
#[path = "../../ui/src/suggestion.rs"]
mod suggestion;
#[allow(dead_code)]
#[path = "../../ui/src/trace.rs"]
mod trace;

use serde_json::{Value, json};

#[test]
fn a_payload_that_was_left_out_says_how_much() {
    let left_out = json!({ "omitted_bytes": 9000 });
    assert_eq!(
        trace::payload(&left_out).as_deref(),
        Some("(9000 bytes omitted)")
    );
    assert_eq!(trace::payload(&Value::Null), None);
    assert_eq!(
        trace::payload(&json!({ "bytes": 3 })).as_deref(),
        Some(r#"{"bytes":3}"#)
    );
    assert_eq!(trace::milliseconds(51_900), "51.9 ms");
}

#[test]
fn a_whole_payload_is_a_row_for_each_key() {
    let value = serde_json::json!({
        "answer": "unsat",
        "reason_unknown": null,
        "checked": false,
        "lines": ["use step", "close"],
        "ranks": [0],
    });
    let rows = trace::fields(&value).unwrap();
    let row = |key: &str| rows.iter().find(|row| row.0 == key).unwrap().1.join("|");
    assert_eq!(row("answer"), "unsat");
    assert_eq!(row("reason_unknown"), "none");
    assert_eq!(row("checked"), "no");
    assert_eq!(row("lines"), "use step|close");
    assert_eq!(row("ranks"), "[0]");
    assert!(trace::fields(&serde_json::json!({"omitted_bytes": 9000})).is_none());
    assert!(trace::fields(&serde_json::json!("text")).is_none());
}

/// The proposal is shown as the text will read with it: the empty line
/// between the rules and the argument, each line as far in as the edit
/// puts it, and what the edit keeps between its lines.
#[test]
fn a_proposal_is_laid_out_as_the_text_will_read() {
    use suggestion::{Shown, Suggestion};
    let written = |text: &str| json!({ "text": text, "depth": 0 });
    let whole = "proof t {\n}\n";
    let reply = json!({
        "edit": { "start": 10, "end": 10, "text": "    P by p\n\n    Q by P\n    close\n" },
        "lines": [written("P by p"), written("Q by P"), written("close")],
        "explained": true,
    });
    let reply = Suggestion::parse(&reply.to_string()).unwrap();
    let new = |indent, line| Shown::New { indent, line };
    assert_eq!(
        reply.page(whole).unwrap(),
        [new(0, 0), Shown::Blank, new(0, 1), new(0, 2)]
    );
    assert_eq!(reply.explained, Some(true));

    // An edit that fills an arm and goes on after the block: it starts
    // after the indentation of the line it replaces.
    let half = "proof t {\n    if G {\n    } else {\n        R by s\n    }\n    close\n}\n";
    let start = half.find("} else").unwrap();
    let end = half.find("close").unwrap();
    let reply = json!({
        "edit": { "start": start, "end": end,
            "text": "    S by l\n    } else {\n        R by s\n    }\n    R by not G\n    " },
        "lines": [written("S by l"), written("R by not G")],
    });
    let reply = Suggestion::parse(&reply.to_string()).unwrap();
    let kept = |indent, text| Shown::Kept { indent, text };
    assert_eq!(
        reply.page(half).unwrap(),
        [
            new(4, 0),
            kept(0, "} else {"),
            kept(4, "R by s"),
            kept(0, "}"),
            new(0, 1)
        ]
    );
    // An `else` put behind the brace of its `if` stands as far in as it.
    let open = "proof t {\n    if G {\n        R by s\n    }\n    close\n}\n";
    let start = open.find("    }\n").unwrap() + 5;
    let reply = json!({
        "edit": { "start": start, "end": start, "text": " else {\n        R by l\n    }" },
        "lines": [written("else {"), written("R by l"), written("}")],
    });
    let reply = Suggestion::parse(&reply.to_string()).unwrap();
    assert_eq!(reply.page(open).unwrap(), [new(0, 0), new(4, 1), new(0, 2)]);
    // A line put between the braces of a case is shown with its heading.
    let case = "match o {\n    Z { }\n}\n";
    let start = case.find('Z').unwrap();
    let filled = json!({
        "edit": { "start": start, "end": start + 3, "text": "Z { P by z" },
        "lines": [written("P by z")],
    });
    let filled = Suggestion::parse(&filled.to_string()).unwrap();
    let text = "Z { P by z }".to_owned();
    let within = Shown::Within {
        indent: 0,
        line: 0,
        text,
    };
    assert_eq!(filled.page(case).unwrap(), [within]);
    // A text the edit was not made for has no such page.
    assert_eq!(reply.page("short"), None);
}
