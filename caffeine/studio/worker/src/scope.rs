//! What is in scope at a cursor: the language's own answer, and with it
//! where the text declares each spec, so that a use can lead to the spec
//! it names. The places are the parser's own.

use caffeine_front::{parser, service::scope_source};
use caffeine_kernel::syntax::DeclKind;
use serde_json::{Value, json};

/// The JSON of `caffeine_front::service::scope_source`; a reply of status
/// `scope` gains `declarations`, a list of `{"name", "line", "column"}`,
/// one-based, in source order.
pub fn scope_json(source: &str, offset: usize) -> String {
    let answer = scope_source(source, offset);
    let Ok(Value::Object(mut reply)) = serde_json::from_str(&answer) else {
        return answer;
    };
    if reply.get("status") != Some(&json!("scope")) {
        return answer;
    }
    let Ok(document) = parser::parse(source) else {
        return answer;
    };
    let specs = document.decls.iter().filter_map(|decl| match decl.kind {
        DeclKind::Axiom(..) | DeclKind::Theorem { .. } => Some(json!({
            "name": decl.name,
            "line": decl.pos.line,
            "column": decl.pos.column,
        })),
        _ => None,
    });
    reply.insert("declarations".to_owned(), specs.collect());
    Value::Object(reply).to_string()
}
