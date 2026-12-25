//! R-POINT-01. How much a reply may show. What is shown never decides a
//! verdict: past this size a row keeps its place and says that it is cut.
use super::range;
use caffeine_proofs::replay::Fact;
use serde_json::{Value, json};
use std::fmt::{self, Display, Write};

// Bytes of rows in one reply.
const REPLY: usize = 4_194_304;
// Bytes of a formula in a cut row.
const START: usize = 80;

pub(super) struct Room {
    left: usize,
    pub cut: usize,
}

impl Room {
    pub fn new() -> Self {
        Self {
            left: REPLY,
            cut: 0,
        }
    }

    pub fn full(&self) -> bool {
        self.left == 0
    }

    pub fn take(&mut self, row: &Value) {
        self.left = self.left.saturating_sub(row.to_string().len());
    }

    /// The text, or only its start if there is no room for more.
    pub fn text(&self, text: &impl Display) -> String {
        if self.full() {
            start(text)
        } else {
            text.to_string()
        }
    }

    /// Name a row as cut.
    pub fn cut(&mut self, row: &mut Value) {
        row["cut"] = Value::Bool(true);
        self.cut += 1;
    }
}

/// A row with no room left: its place, and the start of its formula.
pub(super) fn fact(fact: &Fact) -> Value {
    json!({
        "formula": start(&fact.formula), "span": range(&fact.span), "cut": true,
        "reason_kind": "cut", "reason": "", "inputs": [], "witnesses": [],
    })
}

struct Start(String);

impl Write for Start {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.push_str(text);
        if self.0.len() > START {
            return Err(fmt::Error);
        }
        Ok(())
    }
}

// Stop writing as soon as the start is there.
fn start(text: &impl Display) -> String {
    let mut out = Start(String::new());
    if write!(out, "{text}").is_ok() {
        return out.0;
    }
    let end = (0..=START).rev().find(|&at| out.0.is_char_boundary(at));
    out.0.truncate(end.unwrap_or(0));
    out.0 + "…"
}
