use crate::syntax::{Expr, Pos};
use std::collections::{BTreeMap, BTreeSet};

/// An open sequent for untrusted discovery. It never counts as a proof.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub theorem: String,
    pub case: Option<String>,
    /// Zero-based intermediate statement in this arm, or the final result.
    pub check: Option<usize>,
    pub locals: BTreeMap<String, String>,
    pub globals: BTreeMap<String, Expr>,
    /// Generated clause names for each admitted definition, in equation order.
    pub definitions: BTreeMap<String, Vec<String>>,
    /// Ground products of validated uses, in source order.
    pub instances: Vec<(Pos, String, Vec<Expr>)>,
    pub hypotheses: BTreeMap<String, Expr>,
    pub goal: Expr,
    pub original: String,
    pub signatures: BTreeMap<String, (Vec<String>, String)>,
    /// Visible names that a generated binder or proof label must avoid.
    pub reserved: BTreeSet<String>,
}

/// Inspection of the original case and its submitted ground proof.
/// These reports are display artifacts and carry no authority during replay.
#[derive(Clone, Debug)]
pub struct CloseCase {
    pub goal: Obligation,
    /// Blocked recursive application and the exact claim needed above it.
    pub decrease: Option<(Pos, String)>,
    /// Replay stopped before reaching an editable goal. Never query a later slot.
    pub interrupted_at: Option<Pos>,
    pub open: Option<String>,
    /// A locally complete arm can still be open because its group is unfinished.
    /// This flag guides editing only. It cannot certify the group.
    pub needs_search: bool,
    pub steps: Vec<String>,
    /// Ground facts and local witnesses contributed by each validated use.
    pub effects: Vec<String>,
    /// Local premises that the ground checker skips because they contain quantifiers.
    pub omitted: Vec<String>,
}

/// A structural address in a parsed proof. The frontend maps source offsets
/// to these boundaries. Neither addressing nor inspection can certify a proof.
#[derive(Clone, Copy, Debug)]
pub struct ProgramPoint<'a> {
    /// Zero-based arm indices, outermost first.
    pub path: &'a [usize],
    /// Number of complete proof lines before this point in its block.
    pub lines: usize,
    /// The split has ended, even if the following close is still ahead.
    pub after_split: bool,
    /// Whether the cursor has passed the block's own bare close.
    pub closed: bool,
}

/// The source owner of a visible fact, independent of byte positions.
#[derive(Clone, Copy, Debug)]
pub enum FactOrigin {
    Premise,
    Induction,
    Line(usize),
    Prefix(usize),
    Guard(usize),
}

#[derive(Debug)]
pub struct VisibleFact {
    pub kind: &'static str,
    pub label: Option<String>,
    pub text: String,
    pub local_to_goal: bool,
    pub origin: FactOrigin,
    /// Position of the first committed statement that matches this use's decrease.
    pub licensed_by: Option<Pos>,
}

/// An unproved decrease at a particular recursive use.
#[derive(Debug)]
pub struct VisibleDecrease {
    pub text: String,
    pub pos: Pos,
    /// Arm name when this goal is shown at a split's join.
    pub arm: Option<String>,
}

#[derive(Debug)]
pub struct ProofScope {
    pub path: Vec<String>,
    /// Active proof-local term names and their source sorts, from committed replay.
    pub bindings: BTreeMap<String, String>,
    pub facts: Vec<VisibleFact>,
    pub goals: Vec<String>,
    pub decreases: Vec<VisibleDecrease>,
    /// When present, the first goal is this intermediate check.
    pub check: Option<usize>,
    /// A failed transition leaves the last successful prefix visible.
    pub error: Option<String>,
    /// The failed transition, independent of the current cursor.
    pub error_pos: Option<Pos>,
}
