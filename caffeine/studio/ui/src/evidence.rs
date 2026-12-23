//! What Z3 reported about arithmetic, set out in parts: the reply's typed
//! record of an event says which rows there are, their numbers and the
//! assertions they are tied to, and the language's own sentence for the
//! event has each of them in words. The sentence is taken apart only along
//! the separators the language puts in it, and only when its parts agree
//! with the record; otherwise the event is left to its sentence.

use serde_json::Value;

/// A row of an event: something Z3 held, and what the reply ties it to.
#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    /// The number the row is multiplied by, as the reply writes it.
    pub coefficient: Option<String>,
    pub text: String,
    /// The assertion of the query the row is tied to, zero-based.
    pub assertion: Option<usize>,
    /// How it is tied, when the reply says: `normalized` is a match the
    /// reply found afterwards, for inspection only.
    pub binding: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Evidence {
    /// A whole assertion as it was and as Z3 rewrote it.
    Rewrite {
        before: String,
        after: String,
        assertion: Option<usize>,
    },
    /// Rows that cannot all hold, each with its number.
    Conflict(Vec<Row>),
    /// A bound Z3 derived, and the rows it may have come from.
    Bound { conclusion: String, rows: Vec<Row> },
    /// What follows because the values are whole numbers, and from what.
    Cut { conclusion: String, rows: Vec<Row> },
}

/// The parts of `text` between occurrences of `separator` that are inside
/// no brackets.
fn split<'a>(text: &'a str, separator: &str) -> Vec<&'a str> {
    let (mut parts, mut depth, mut start) = (Vec::new(), 0usize, 0usize);
    for (at, letter) in text.char_indices() {
        match letter {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            _ if depth == 0 && at >= start && text[at..].starts_with(separator) => {
                parts.push(&text[start..at]);
                start = at + separator.len();
            }
            _ => {}
        }
    }
    parts.push(&text[start..]);
    parts
}

fn place(value: &Value) -> Option<usize> {
    usize::try_from(value.as_u64()?).ok()
}

/// The rows of the record with their words from `listed`, which has them
/// in the same order. A weighted row is written `number × (words)`.
fn rows(data: &Value, listed: &str, weighted: bool) -> Option<Vec<Row>> {
    let records = data.get("rows")?.as_array()?;
    let words = split(listed, ", ");
    if words.len() != records.len() {
        return None;
    }
    let row = |(record, words): (&Value, &str)| {
        let coefficient = record.get("coefficient").and_then(Value::as_str);
        let text = match weighted {
            true => {
                let rest = words.strip_prefix(coefficient?)?.strip_prefix(" × ")?;
                rest.strip_prefix('(')?.strip_suffix(')')?
            }
            false => words,
        };
        Some(Row {
            coefficient: coefficient.filter(|_| weighted).map(str::to_owned),
            text: text.to_owned(),
            assertion: record.get("assertion").and_then(place),
            binding: (record.get("binding").and_then(Value::as_str)).map(str::to_owned),
        })
    };
    records.iter().zip(words).map(row).collect()
}

/// The typed record `data` of an arithmetic event with the words of its
/// `sentence`, or nothing when the two do not fit one another.
pub fn read(sentence: &str, data: &Value) -> Option<Evidence> {
    let parts = split(sentence, " · ");
    match (data.get("kind")?.as_str()?, parts.as_slice()) {
        ("rewrite", [_, change]) => {
            let [before, after] = split(change, " → ").try_into().ok()?;
            Some(Evidence::Rewrite {
                before: before.to_owned(),
                after: after.to_owned(),
                assertion: data.get("assertion").and_then(place),
            })
        }
        ("linear_conflict", [_, listed]) => Some(Evidence::Conflict(rows(data, listed, true)?)),
        ("derived_bound", [_, conclusion, _, listed]) => Some(Evidence::Bound {
            conclusion: conclusion.strip_prefix("conclusion ")?.to_owned(),
            rows: rows(data, listed, true)?,
        }),
        ("integer_cut", [_, conclusion, _, listed]) => Some(Evidence::Cut {
            conclusion: conclusion.strip_prefix("conclusion ")?.to_owned(),
            rows: rows(data, listed, false)?,
        }),
        _ => None,
    }
}

impl Evidence {
    /// What the event is, for someone who has not met the solver's terms.
    pub fn title(&self) -> &'static str {
        match self {
            Evidence::Rewrite { .. } => "Z3 rewrote an assertion",
            Evidence::Conflict(_) => "Z3 found these cannot all hold",
            Evidence::Bound { .. } => "Z3 derived a bound",
            Evidence::Cut { .. } => "Z3 used that the values are whole numbers",
        }
    }

    /// How to read the rows.
    pub fn reading(&self) -> Option<&'static str> {
        match self {
            Evidence::Rewrite { .. } => None,
            Evidence::Conflict(_) => {
                Some("Multiply each by its number and add them up: the sum is impossible.")
            }
            Evidence::Bound { .. } => {
                Some("It may follow from these, each multiplied by its number and added up.")
            }
            Evidence::Cut { .. } => {
                Some("It follows from these only because nothing is a fraction.")
            }
        }
    }

    pub fn conclusion(&self) -> Option<&str> {
        match self {
            Evidence::Bound { conclusion, .. } | Evidence::Cut { conclusion, .. } => {
                Some(conclusion)
            }
            _ => None,
        }
    }

    pub fn rows(&self) -> &[Row] {
        match self {
            Evidence::Conflict(rows)
            | Evidence::Bound { rows, .. }
            | Evidence::Cut { rows, .. } => rows,
            Evidence::Rewrite { .. } => &[],
        }
    }
}
