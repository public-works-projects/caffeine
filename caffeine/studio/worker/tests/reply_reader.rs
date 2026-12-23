//! The interface's reader of the checker's reply, built here because the
//! interface itself builds only for the browser. The reader is the
//! interface's own file, and the last test puts the language's reply to it.

#[allow(dead_code)]
#[path = "../../ui/src/reply.rs"]
mod reply;

use reply::{Form, Reply};
use serde_json::{Value, json};

const TWICE: &str = include_str!("../../../examples/twice.caf");

/// A checked reply with two populated rows under `list`.
fn checked(list: &str) -> String {
    let rows = json!([
        {
            "name": "twice",
            "statement": "(forall v0: A. (P(v0) implies P(f(f(v0)))))",
            "postulates": ["step"],
            "todo": [],
        },
        {
            "name": "later",
            "statement": "(forall v0: A. Q(v0))",
            "postulates": ["step", "base"],
            "todo": ["lemma"],
        },
    ]);
    let mut reply = json!({
        "checked": true, "status": "checked", "summary": "2 specs checked", "error": null,
    });
    reply[list] = rows;
    reply.to_string()
}

fn assert_both_rows(reply: &Reply) {
    assert_eq!(reply.specs.len(), 2);
    let (twice, later) = (&reply.specs[0], &reply.specs[1]);
    assert_eq!(twice.name, "twice");
    assert_eq!(
        twice.statement,
        "(forall v0: A. (P(v0) implies P(f(f(v0)))))"
    );
    assert_eq!(twice.postulates, ["step"]);
    assert!(twice.todo.is_empty());
    assert_eq!(later.name, "later");
    assert_eq!(later.statement, "(forall v0: A. Q(v0))");
    assert_eq!(later.postulates, ["step", "base"]);
    assert_eq!(later.todo, ["lemma"]);
}

#[test]
fn rows_sent_as_theorems_are_read() {
    assert_both_rows(&Reply::parse(&checked("theorems")).unwrap());
}

#[test]
fn rows_sent_as_specs_are_read() {
    assert_both_rows(&Reply::parse(&checked("specs")).unwrap());
}

/// Whichever spelling the language sends today, its rows arrive.
#[test]
fn the_rows_of_the_language_s_own_reply_are_read() {
    let json = caffeine_front::service::check_source(TWICE);
    let sent: Value = serde_json::from_str(&json).unwrap();
    let rows = ["specs", "theorems"].map(|list| sent[list].as_array().map_or(0, Vec::len));
    assert_eq!(rows.iter().sum::<usize>(), 1, "{json}");
    let reply = Reply::parse(&json).unwrap();
    assert!(reply.checked);
    assert_eq!(reply.specs.len(), 1, "{json}");
    assert_eq!(reply.specs[0].name, "twice");
    assert!(!reply.specs[0].statement.is_empty());
    assert_eq!(reply.specs[0].postulates, ["step"]);
}

/// An open or rejected text has an empty list under either spelling.
#[test]
fn an_empty_list_is_read_under_either_name() {
    for list in ["theorems", "specs"] {
        let mut reply = json!({ "checked": false, "status": "open", "error": null });
        reply[list] = json!([]);
        assert!(Reply::parse(&reply.to_string()).unwrap().specs.is_empty());
    }
}

/// One postulate written each way, and a third the map says nothing of.
const BOTH: &str = "sort A
predicate P(A)
predicate Q(A)
postulate spec law(x: A) { P(x) }
spec claim(x: A) { P(x) implies Q(x) }
postulate claim
spec both(a: A) { Q(a) }
proof both {
    allow law
    allow claim
    use law(a)
    use claim(a)
    close
}
";

/// The language says how each postulate was written, and the names a proof
/// rests on fall into the two groups by it, in the order they were given.
#[test]
fn postulates_are_grouped_by_the_form_the_language_reports() {
    let json = caffeine_front::service::check_source(BOTH);
    let reply = Reply::parse(&json).unwrap();
    assert!(reply.checked, "{json}");
    let groups = reply.by_form(&reply.postulates);
    assert_eq!(
        groups,
        [(Form::Inline, vec!["law"]), (Form::Separate, vec!["claim"])],
        "{json}"
    );
    assert_eq!(reply.by_form(&reply.specs[0].postulates), groups);
    let twice = Reply::parse(&caffeine_front::service::check_source(TWICE)).unwrap();
    assert_eq!(
        twice.by_form(&twice.postulates),
        [(Form::Inline, vec!["step"])]
    );
}

/// Without the map every name keeps the ordinary label; a name the map
/// lacks or says an unknown word of does too, and no group is empty.
#[test]
fn postulates_keep_the_ordinary_label_where_the_form_is_not_told() {
    let reply = Reply::parse(&checked("specs")).unwrap();
    let names = &reply.specs[1].postulates;
    assert_eq!(reply.by_form(names), [(Form::Untold, vec!["step", "base"])]);
    let mut told: Value = serde_json::from_str(&checked("specs")).unwrap();
    told["postulate_forms"] = json!({ "step": "separate", "base": "elsewhere" });
    let reply = Reply::parse(&told.to_string()).unwrap();
    assert_eq!(
        reply.by_form(names),
        [(Form::Separate, vec!["step"]), (Form::Untold, vec!["base"])]
    );
    assert!(reply.by_form(&[]).is_empty());
}
