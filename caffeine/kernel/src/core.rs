//! Typed first-order terms and definitions checked independently of proof replay.
mod binding;
mod environment;
pub(crate) mod ground;
mod printing;
#[cfg(test)]
mod tests;

use crate::syntax::{Error, Pos};
use std::collections::BTreeMap;
use std::sync::Arc;

pub use environment::Env;
pub(crate) use environment::Unfolder;

const BOOL: &str = "Bool";
const EXPRESSION_DEPTH: usize = 256;
const EXPRESSION_NODES: usize = 500_000;

pub type Locals = BTreeMap<String, String>;

/// Its fields are private so source expressions enter Core only through lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term(Arc<Node>);

#[derive(Debug, PartialEq, Eq)]
struct Node {
    sort: Arc<str>,
    kind: Kind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    Local(String),
    Bound(usize),
    App(String, Vec<Term>),
    Eq(Term, Term),
    Or(Term, Term),
    Imp(Term, Term),
    Forall(Arc<str>, Term),
    False,
}

impl Term {
    pub(crate) fn require_size(&self, outer_depth: usize, pos: Pos) -> Result<(), Error> {
        let mut remaining = EXPRESSION_NODES;
        if self.fits(outer_depth, &mut remaining) {
            Ok(())
        } else {
            Err(pos.error("typed expression size or depth limit exceeded"))
        }
    }

    fn new(sort: impl Into<Arc<str>>, kind: Kind) -> Self {
        Self(Arc::new(Node {
            sort: sort.into(),
            kind,
        }))
    }

    fn with_kind(&self, kind: Kind) -> Self {
        Self::new(Arc::clone(&self.0.sort), kind)
    }

    fn kind(&self) -> &Kind {
        &self.0.kind
    }

    pub fn sort(&self) -> &str {
        &self.0.sort
    }

    pub fn as_imp(&self) -> Option<(&Term, &Term)> {
        match self.kind() {
            Kind::Imp(left, right) => Some((left, right)),
            _ => None,
        }
    }

    pub(crate) fn as_negation(&self) -> Option<&Term> {
        let (left, right) = self.as_imp()?;
        matches!(right.kind(), Kind::False).then_some(left)
    }

    pub fn as_or(&self) -> Option<(&Term, &Term)> {
        match self.kind() {
            Kind::Or(left, right) => Some((left, right)),
            _ => None,
        }
    }

    pub fn as_forall(&self) -> Option<&str> {
        match self.kind() {
            Kind::Forall(sort, _) => Some(sort),
            _ => None,
        }
    }

    pub fn as_app(&self) -> Option<(&str, &[Term])> {
        match self.kind() {
            Kind::App(name, args) => Some((name, args)),
            _ => None,
        }
    }

    pub fn imp(left: Term, right: Term) -> Term {
        assert_eq!(left.sort(), BOOL);
        assert_eq!(right.sort(), BOOL);
        Self::new(BOOL, Kind::Imp(left, right))
    }

    fn local_name(&self) -> Option<&str> {
        match self.kind() {
            Kind::Local(name) => Some(name),
            _ => None,
        }
    }

    /// Constructs an equality from two terms of the same sort.
    #[cfg(test)]
    pub fn eq(left: Term, right: Term) -> Term {
        assert_eq!(left.sort(), right.sort());
        Term::new(BOOL, Kind::Eq(left, right))
    }
}

fn expect_sort(term: &Term, sort: &str, pos: Pos) -> Result<(), Error> {
    if term.sort() != sort {
        return Err(pos.error(format!(
            "expected sort `{sort}`, got `{}` in `{term}`",
            term.sort()
        )));
    }
    Ok(())
}
