//! R-STEPS-21. Find the rows that state a formula by its key, so a line
//! does not compare itself with every earlier row.
use super::*;
use crate::key::Key;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Form {
    Whole,
    // One part of an `and`, or one direction of an `iff`.
    Piece,
}

#[derive(Default)]
pub(super) struct Index<'a> {
    rows: BTreeMap<Key<'a>, Vec<(usize, Form)>>,
    // Rows that can replace a term or a formula in another row.
    swaps: Vec<usize>,
}

impl<'a> Index<'a> {
    fn forms<'k>(fact: &'k Fact<'a>) -> impl Iterator<Item = (&'k Key<'a>, Form)> {
        let parts = match &fact.key {
            Key::And(parts) => parts.as_slice(),
            _ => &[],
        };
        let pieces = parts.iter().chain(&fact.directions);
        std::iter::once((&fact.key, Form::Whole)).chain(pieces.map(|key| (key, Form::Piece)))
    }

    fn swaps(fact: &Fact) -> bool {
        matches!(
            fact.formula,
            Formula::Iff(..) | Formula::Atomic(Atom::Equal(..))
        )
    }

    fn find(&self, key: &Key<'a>) -> &[(usize, Form)] {
        self.rows.get(key).map_or(&[], Vec::as_slice)
    }
}

// Every change to the list of facts goes through these two.
impl<'a> Proof<'a> {
    pub(super) fn push_fact(&mut self, fact: Fact<'a>) {
        let id = self.facts.len();
        for (key, form) in Index::forms(&fact) {
            if let Some(ids) = self.index.rows.get_mut(key) {
                ids.push((id, form));
            } else {
                self.index.rows.insert(key.clone(), vec![(id, form)]);
            }
        }
        if Index::swaps(&fact) {
            self.index.swaps.push(id);
        }
        self.facts.push(fact);
    }

    pub(super) fn truncate_facts(&mut self, end: usize) {
        for fact in self.facts.drain(end.min(self.facts.len())..) {
            for (key, _) in Index::forms(&fact) {
                if let Some(ids) = self.index.rows.get_mut(key) {
                    ids.retain(|&(id, _)| id < end);
                }
            }
        }
        self.index.swaps.retain(|&id| id < end);
    }
}

// A row seen from one scope. Lines come before conditionals, and rows
// from further out before others.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct Seen {
    conditional: bool,
    away: bool,
    scope: usize,
    id: usize,
}

impl<'a> Proof<'a> {
    fn seen(&self, scope: usize, ids: &[usize], work: &mut usize) -> Option<Vec<Seen>> {
        *work = work.checked_sub(1 + ids.len())?;
        let mut found = vec![];
        for &id in ids {
            let fact = &self.facts[id];
            if self.visible(fact, scope, work)? {
                found.push(Seen {
                    conditional: fact.conditional(),
                    away: !self.ancestor(fact.scope, scope),
                    scope: fact.scope,
                    id,
                });
            }
        }
        found.sort_unstable();
        Some(found)
    }

    fn rows_at(&mut self, scope: usize, ids: &[usize], span: &Span) -> Result<Vec<Seen>> {
        let mut work = self.work;
        let Some(found) = self.seen(scope, ids, &mut work) else {
            return fail(
                "unsupported",
                span.clone(),
                "Steps visibility work limit exceeded",
            );
        };
        self.work = work;
        Ok(found)
    }

    fn hits(&self, key: &Key<'a>, form: Option<Form>) -> Vec<usize> {
        let hits = self.index.find(key).iter();
        let hits = hits.filter(|hit| form.is_none_or(|form| form == hit.1));
        let mut ids: Vec<_> = hits.map(|hit| hit.0).collect();
        ids.dedup();
        ids
    }

    /// The first visible row that is this whole formula.
    pub(super) fn row_for(
        &mut self,
        scope: usize,
        key: &Key<'a>,
        span: &Span,
    ) -> Result<Option<usize>> {
        let ids = self.hits(key, Some(Form::Whole));
        Ok(self.rows_at(scope, &ids, span)?.first().map(|row| row.id))
    }

    /// Visible rows that state this formula or have it as a piece.
    pub(super) fn rows_with(
        &mut self,
        scope: usize,
        key: &Key<'a>,
        span: &Span,
    ) -> Result<Vec<usize>> {
        let ids = self.hits(key, None);
        let rows = self.rows_at(scope, &ids, span)?;
        Ok(rows.into_iter().map(|row| row.id).collect())
    }

    pub(super) fn swaps_at(&mut self, scope: usize, span: &Span) -> Result<Vec<usize>> {
        let ids = self.index.swaps.clone();
        let rows = self.rows_at(scope, &ids, span)?;
        Ok(rows.into_iter().map(|row| row.id).collect())
    }

    /// For every open scope, the row that gives a cited formula: a whole
    /// row if there is one, or else a piece of a row.
    pub(super) fn cited(
        &mut self,
        instance: &Formula<'a>,
        span: &Span,
    ) -> Result<Vec<Option<Vec<Witness>>>> {
        self.charge(self.scopes.len() + instance.to_string().len(), span)?;
        let key = Key::of(instance);
        let forms = [Form::Whole, Form::Piece].map(|form| self.hits(&key, Some(form)));
        let mut found = vec![None; self.scopes.len()];
        for (scope, found) in found.iter_mut().enumerate() {
            if self.scopes[scope].frame != self.active {
                continue;
            }
            for ids in &forms {
                let rows = self.rows_at(scope, ids, span)?.into_iter();
                *found = rows
                    .min_by_key(|row| (row.away, row.scope, row.id))
                    .map(|row| super::rows(&[row.id]));
                if found.is_some() {
                    break;
                }
            }
        }
        Ok(found)
    }
}
