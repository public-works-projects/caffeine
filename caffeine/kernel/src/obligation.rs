use crate::syntax::{Expr, Pos};
use std::collections::{BTreeMap, BTreeSet};

/// An open sequent for untrusted discovery. It never counts as a proof.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub theorem: String,
    pub case: Option<String>,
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
