//! The rows of a proof: what each says, how it came to be and where it
//! stands.
use super::*;

pub struct Fact<'a> {
    pub(super) identity: bool,
    pub(super) key: caffeine_language::key::Key<'a>,
    // The key that the judge would give it.
    pub(super) same: caffeine_language::key::Key<'a>,
    pub(super) directions: Vec<caffeine_language::key::Key<'a>>,
    pub(super) iff_views: Vec<Formula<'a>>,
    // The instance of the named rule on this line, kept for `unrestrict`.
    pub(super) rule: Option<Formula<'a>>,
    pub formula: Formula<'a>,
    pub span: Span,
    pub reason_span: Option<Span>,
    pub origin: Origin<'a>,
    pub scope: usize,
    pub support: Vec<usize>,
    pub(super) cursor: usize,
    pub bindings: Vec<[usize; 2]>,
    pub discharged: Vec<usize>,
    pub notices: Vec<Notice>,
    /// For display: the row that says the reason, if the judge needed none
    /// because the reason is true by its form.
    pub said: Option<usize>,
}

pub enum Notice {
    Already(Vec<usize>),
    IdleCover {
        assumptions: Vec<usize>,
        witnesses: Vec<usize>,
    },
    /// A part of a value that may lack it.
    Unsure(String),
}

/// How a row came to be. What states something new carries the approval of
/// the judge. The others only suppose, split, or restate as an implication.
pub enum Origin<'a> {
    Conditional {
        body: usize,
        guards: Vec<usize>,
    },
    Part {
        source: usize,
        ordinal: usize,
    },
    Assume,
    Opened {
        source: usize,
        assumption: usize,
        approval: Approval,
    },
    Refl(Approval),
    Selected {
        reading: &'static str,
        citation: String,
        cited: Vec<Witness>,
        partners: Vec<Vec<Witness>>,
        approval: Approval,
    },
    Application {
        reason: Term<'a>,
        partners: Vec<Vec<Witness>>,
        approval: Approval,
    },
}

impl Fact<'_> {
    pub fn sources(&self) -> Vec<usize> {
        ids(&self.inputs())
    }
    pub fn shown_sources(&self) -> Vec<usize> {
        let mut sources = self.sources();
        if sources.is_empty() {
            sources.extend(self.said);
        }
        sources
    }
    pub(super) fn inputs(&self) -> Vec<Witness> {
        use Origin::*;
        match &self.origin {
            Refl(_) | Assume => vec![],
            Conditional { body, guards } => vec![Witness {
                id: *body,
                under: guards.clone(),
            }],
            Selected {
                cited, partners, ..
            } => cited
                .iter()
                .chain(partners.iter().flatten())
                .cloned()
                .collect(),
            Part { source, .. } => rows(&[*source]),
            Opened {
                source, assumption, ..
            } => rows(&[*source, *assumption]),
            Application { partners, .. } => partners.iter().flatten().cloned().collect(),
        }
    }
}

pub struct Scope {
    pub frame: usize,
    pub arm: Option<Arm>,
    pub(super) label: usize,
    pub(super) context: BTreeMap<usize, usize>,
    pub parent: Option<usize>,
    pub assumption: Option<usize>,
    // The path that a branch supposes again here.
    pub(super) again: Option<usize>,
    pub span: Span,
}

impl Scope {
    /// The rows that this scope supposes.
    pub fn guards(&self) -> Vec<usize> {
        match (&self.arm, self.assumption) {
            (Some(arm), _) => arm.guards.clone(),
            (None, Some(a)) => vec![a],
            (None, None) => vec![],
        }
    }
}

pub struct Goal<'a> {
    pub scope: usize,
    pub formula: Formula<'a>,
    pub opened: Option<usize>,
}
