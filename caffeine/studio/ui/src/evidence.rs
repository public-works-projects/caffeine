//! What Z3 reported about arithmetic, set out in parts: the reply's typed
//! record of an event says which rows there are, their numbers, their words
//! and the assertions they are tied to. Words the reply does not give are
//! unavailable, and a record of a kind this file does not know is left to
//! the language's sentence for the event.
//!
//! Beside it, the proposed `arith` lines as the steps they are, for the
//! account of what the language itself checked.

use serde_json::Value;

/// A row of an event: something Z3 held, and what the reply ties it to.
#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    /// The number the row is multiplied by, as the reply writes it.
    pub coefficient: Option<String>,
    /// The row in words; none when the reply leaves them out.
    pub text: Option<String>,
    /// The assertion of the query the row is tied to, zero-based.
    pub assertion: Option<usize>,
    /// How it is tied, when the reply says. A tie is an aid to the reader
    /// and never says what Z3 used.
    pub binding: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Evidence {
    /// A whole assertion as it was and as Z3 rewrote it.
    Rewrite {
        before: Option<String>,
        after: Option<String>,
        assertion: Option<usize>,
    },
    /// Rows that cannot all hold, each with its number.
    Conflict(Vec<Row>),
    /// A bound Z3 derived, and the rows it may have come from.
    Bound {
        conclusion: Option<String>,
        rows: Vec<Row>,
    },
    /// What follows because the values are whole numbers, and from what.
    Cut {
        conclusion: Option<String>,
        rows: Vec<Row>,
        /// How Z3 itself combined the rows, when its report was captured.
        derivation: Option<Derivation>,
    },
}

/// Z3's own derivation of a cut: the rows it added up, each with its
/// number, what the sum is bounded by, and that bound rounded down.
#[derive(Clone, Debug, PartialEq)]
pub struct Derivation {
    pub premises: Vec<Premise>,
    pub pre_floor: String,
    pub floor: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Premise {
    /// Into the rows of the event, zero-based.
    pub row: usize,
    /// A lower bound is turned about, both sides negated, before it is
    /// multiplied.
    pub lower: bool,
    pub coefficient: String,
}

/// The derivation as the reply gives it, whole or not at all: a number is
/// never supplied for a row the reply gives none for.
fn derivation(hnf: &Value, rows: usize) -> Option<Derivation> {
    let premise = |record: &Value| {
        let lower = match record.get("direction")?.as_str()? {
            "upper" => false,
            "lower" => true,
            _ => return None,
        };
        Some(Premise {
            row: record
                .get("row")
                .and_then(place)
                .filter(|row| *row < rows)?,
            lower,
            coefficient: words(record.get("coefficient"))?,
        })
    };
    let premises = hnf.get("premises")?.as_array()?.iter().map(premise);
    Some(Derivation {
        premises: premises.collect::<Option<_>>()?,
        pre_floor: words(hnf.get("pre_floor"))?,
        floor: words(hnf.get("floor"))?,
    })
}

fn place(value: &Value) -> Option<usize> {
    usize::try_from(value.as_u64()?).ok()
}

fn words(value: Option<&Value>) -> Option<String> {
    value?.as_str().map(str::to_owned)
}

fn rows(data: &Value, weighted: bool) -> Option<Vec<Row>> {
    let row = |record: &Value| Row {
        coefficient: words(record.get("coefficient")).filter(|_| weighted),
        text: words(record.get("text")),
        assertion: record.get("assertion").and_then(place),
        binding: words(record.get("binding")),
    };
    Some(data.get("rows")?.as_array()?.iter().map(row).collect())
}

/// The typed record `data` of an arithmetic event, or nothing when it is
/// of a kind this file does not know.
pub fn read(data: &Value) -> Option<Evidence> {
    let conclusion = || words(data.get("conclusion")?.get("text"));
    match data.get("kind")?.as_str()? {
        "rewrite" => Some(Evidence::Rewrite {
            before: words(data.get("before_text")),
            after: words(data.get("after_text")),
            assertion: data.get("assertion").and_then(place),
        }),
        "linear_conflict" => Some(Evidence::Conflict(rows(data, true)?)),
        "derived_bound" => Some(Evidence::Bound {
            conclusion: conclusion(),
            rows: rows(data, true)?,
        }),
        "integer_cut" => {
            let rows = rows(data, false)?;
            let derivation = (data.get("hnf")).and_then(|hnf| derivation(hnf, rows.len()));
            Some(Evidence::Cut {
                conclusion: conclusion(),
                rows,
                derivation,
            })
        }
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
            Evidence::Cut { .. } => None,
        }
    }

    /// The conclusion of an event that has one: its words, when given.
    pub fn conclusion(&self) -> Option<Option<&str>> {
        match self {
            Evidence::Bound { conclusion, .. } | Evidence::Cut { conclusion, .. } => {
                Some(conclusion.as_deref())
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

/// A proposed `arith` line as the step it is.
#[derive(Clone, Debug, PartialEq)]
pub struct Working {
    pub name: String,
    pub statement: String,
    pub by: By,
}

#[derive(Clone, Debug, PartialEq)]
pub enum By {
    /// Earlier facts added up, each with its multiplier.
    Sum(Vec<(String, String)>),
    /// An earlier fact divided by a whole number, and rounded.
    Round { of: String, divisor: String },
}

/// The line `arith name: statement by lin n a, n b` or `… by round a n`,
/// as proposed; nothing for a line of any other shape.
pub fn working(line: &str) -> Option<Working> {
    let (name, rest) = line.trim().strip_prefix("arith ")?.split_once(": ")?;
    let (statement, by) = rest.rsplit_once(" by ")?;
    let (rule, given) = by.split_once(' ')?;
    let pair = |words: &str| {
        let (first, second) = words.trim().split_once(' ')?;
        let whole = !first.contains(' ') && !second.contains(' ');
        whole.then(|| (first.to_owned(), second.to_owned()))
    };
    let by = match rule {
        "lin" => By::Sum(given.split(", ").map(pair).collect::<Option<_>>()?),
        "round" => {
            let (of, divisor) = pair(given)?;
            By::Round { of, divisor }
        }
        _ => return None,
    };
    Some(Working {
        name: name.to_owned(),
        statement: statement.to_owned(),
        by,
    })
}

/// The proposed lines that add facts up and then divide and round the sum:
/// the sum, then the rounding of it. Nothing unless the lines have exactly
/// one rounding and it is of a sum among them.
pub fn rounding(lines: &[String]) -> Option<(Working, Working)> {
    let read: Vec<Working> = lines.iter().filter_map(|line| working(line)).collect();
    let mut rounds = read
        .iter()
        .filter(|line| matches!(line.by, By::Round { .. }));
    let (round, None) = (rounds.next()?, rounds.next()) else {
        return None;
    };
    let By::Round { of, .. } = &round.by else {
        return None;
    };
    let sum = read.iter().find(|line| &line.name == of)?;
    matches!(sum.by, By::Sum(_)).then(|| (sum.clone(), round.clone()))
}
