//! The focus: the proof, and within it the arm, that the cursor of the
//! source editor last used is in, with what the language says is in scope
//! at that cursor. Every view of one proof or one case shows what belongs
//! to it.
//!
//! The lookup is the one function `read`, over the language's own answer
//! for a cursor. No view asks anything else where the cursor is.

use std::ops::Range;

use serde::Deserialize;

/// The innermost arm around the cursor, or the whole proof outside every arm.
#[derive(Clone, Debug, PartialEq)]
pub struct Focus {
    pub spec: String,
    /// The arms entered, outermost first; empty outside every arm.
    pub path: Vec<String>,
    /// From the pattern, or the proof's first word, through the closing
    /// brace. Half-open, in zero-based UTF-8 bytes of the text asked about.
    pub span: Span,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// What is in scope at one cursor.
#[derive(Clone, Debug, PartialEq)]
pub struct Scope {
    pub focus: Focus,
    /// The statement the cursor is on; empty between statements.
    pub line: Span,
    /// The variables of the proof at the cursor, in the order of the text.
    pub bindings: Vec<Binding>,
    /// In the order they came into scope.
    pub facts: Vec<Fact>,
    pub goals: Vec<Goal>,
    /// The specs the search may use here.
    pub allows: Vec<Allow>,
    /// Why replay stopped before the cursor. What is listed is then the
    /// state the rejected step was given.
    pub error: Option<String>,
    /// The specs the text declares, for a use to lead to its own.
    pub declarations: Vec<Declaration>,
}

/// A variable a proof has at one place: its name, its sort as the text
/// writes sorts, and where the text names it, when that is one place.
#[derive(Clone, Debug, PartialEq, Deserialize)]
pub struct Binding {
    pub name: String,
    pub sort: String,
    pub span: Option<Span>,
}

#[derive(Clone, Debug, PartialEq, Deserialize)]
pub struct Fact {
    pub kind: String,
    pub label: Option<String>,
    pub text: String,
    /// Where the text brings it in, when that is one place.
    pub span: Option<Span>,
    /// Private working towards the goal, not a fact later steps may use.
    #[serde(default)]
    pub local_to_goal: bool,
    /// Of a use: what the text names, a spec or a hypothesis, and each
    /// argument as written.
    /// Of a recursive use: the statement check that licensed it.
    pub licensed_by: Option<Span>,
    pub use_name: Option<String>,
    #[serde(default)]
    pub arguments: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Deserialize)]
pub struct Goal {
    pub kind: String,
    pub text: String,
    /// Zero-based among the arm's statement checks; none for the result.
    pub check_index: Option<usize>,
    /// Of a decrease: the use that has to wait for it, and the arm that
    /// use is in when the cursor is past where the arms join.
    pub span: Option<Span>,
    pub arm: Option<String>,
}

/// Where a spec is declared: a one-based line and column, as diagnostics
/// give them.
#[derive(Clone, Debug, PartialEq, Deserialize)]
pub struct Declaration {
    pub name: String,
    pub line: usize,
    pub column: usize,
}

#[derive(Clone, Debug, PartialEq, Deserialize)]
pub struct Allow {
    pub name: String,
    pub span: Span,
}

/// The language's answer for one cursor.
pub enum Point {
    Scope(Scope),
    /// The cursor is in no proof.
    Outside,
    /// There is no answer, and why, in the language's words.
    Unavailable(String),
}

/// The answer for one cursor, and the part of the text where replay or
/// reading stopped, wherever the cursor is.
pub struct Answer {
    pub point: Point,
    pub stopped: Option<Span>,
}

/// The reply as the language serialises it.
#[derive(Deserialize)]
struct Raw {
    status: String,
    #[serde(default)]
    spec: String,
    #[serde(default)]
    path: Vec<String>,
    span: Option<Span>,
    scope_span: Option<Span>,
    #[serde(default)]
    bindings: Vec<Binding>,
    #[serde(default)]
    facts: Vec<Fact>,
    #[serde(default)]
    goals: Vec<Goal>,
    #[serde(default)]
    allows: Vec<Allow>,
    error: Option<String>,
    error_span: Option<Span>,
    #[serde(default)]
    declarations: Vec<Declaration>,
}

/// Read the language's answer for a cursor: the one lookup of the focus.
pub fn read(json: &str) -> Answer {
    let raw: Raw = match serde_json::from_str(json) {
        Ok(raw) => raw,
        Err(err) => {
            return Answer {
                point: Point::Unavailable(format!("unreadable reply: {err}")),
                stopped: None,
            };
        }
    };
    let stopped = raw.error_span;
    let point = match (raw.status.as_str(), raw.span, raw.scope_span) {
        ("scope", Some(line), Some(span)) => Point::Scope(Scope {
            focus: Focus {
                spec: raw.spec,
                path: raw.path,
                span,
            },
            line,
            bindings: raw.bindings,
            facts: raw.facts,
            goals: raw.goals,
            allows: raw.allows,
            error: raw.error,
            declarations: raw.declarations,
        }),
        ("outside", _, _) => Point::Outside,
        ("unavailable", _, _) => Point::Unavailable(raw.error.unwrap_or_default()),
        (status, _, _) => Point::Unavailable(format!("a reply of status `{status}`")),
    };
    Answer { point, stopped }
}

/// A formula as it is shown: without the one pair of brackets the language
/// prints round the whole of it. Brackets that do not enclose the whole
/// stay, as does everything inside.
pub fn bare(formula: &str) -> &str {
    let Some(inner) = formula
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    else {
        return formula;
    };
    // The first bracket closes only at the end if the depth inside never
    // falls below nothing.
    let mut depth = 0i32;
    for letter in inner.chars() {
        match letter {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return formula;
        }
    }
    match depth {
        0 => inner,
        _ => formula,
    }
}

impl Fact {
    /// A use as the text has it: the name, then the arguments if any.
    pub fn origin(&self) -> Option<String> {
        let name = self.use_name.as_ref()?;
        Some(match self.arguments.is_empty() {
            true => name.clone(),
            false => format!("{name}({})", self.arguments.join(", ")),
        })
    }
}

impl Scope {
    /// Where the spec a use names is declared, if it names a spec.
    pub fn declared(&self, name: &str) -> Option<&Declaration> {
        // A use of a spec with sort parameters names it with its tuple of
        // sorts, as in `id[Int]`; the text declares it by the bare name.
        let bare = name.split_once('[').map_or(name, |(bare, _)| bare);
        self.declarations.iter().find(|spec| spec.name == bare)
    }
}

impl Span {
    pub fn range(self) -> Range<usize> {
        self.start..self.end
    }
}

impl Focus {
    /// The innermost arm, which is what the replies call the case.
    pub fn case(&self) -> Option<&str> {
        self.path.last().map(String::as_str)
    }

    /// Whether `other` is the same proof and arm, wherever its text lies.
    pub fn same_place(&self, other: &Self) -> bool {
        self.spec == other.spec && self.path == other.path
    }

    /// Whether something the replies place in `spec`, and in `case` when
    /// they name one, belongs to the focus. Outside every arm the whole
    /// proof does.
    pub fn holds(&self, spec: &str, case: Option<&str>) -> bool {
        self.spec == spec && (self.path.is_empty() || self.case() == case)
    }

    /// As headers say it: the proof, then each arm.
    pub fn label(&self) -> String {
        let arms = self.path.iter().map(|arm| format!(" · {arm}"));
        format!("{}{}", self.spec, arms.collect::<String>())
    }
}
