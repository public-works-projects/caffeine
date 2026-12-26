//! R-STEPS-21. Find the rows that state a formula by its key, so a line
//! does not compare itself with every earlier row.
use super::*;
use caffeine_language::key::Key;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Form {
    Whole,
    // One part of an `and`, or one direction of an `iff`.
    Piece,
}

#[derive(Default)]
pub(super) struct Index<'a> {
    rows: BTreeMap<Key<'a>, Vec<(usize, Form)>>,
    // Rows by each supposition that opens them.
    ways: BTreeMap<Key<'a>, Vec<usize>>,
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

    fn find(&self, key: &Key<'a>) -> &[(usize, Form)] {
        self.rows.get(key).map_or(&[], Vec::as_slice)
    }
}

// Every change to the list of facts goes through these two.
impl<'a> Proof<'a> {
    pub(super) fn push_fact(&mut self, mut fact: Fact<'a>) {
        if !self.names.is_empty() {
            fact.formula = self.outside(fact.scope, &fact.formula);
        }
        let id = self.facts.len();
        for (key, form) in Index::forms(&fact) {
            if let Some(ids) = self.index.rows.get_mut(key) {
                ids.push((id, form));
            } else {
                self.index.rows.insert(key.clone(), vec![(id, form)]);
            }
        }
        for (head, _) in fact.ways() {
            self.index.ways.entry(head).or_default().push(id);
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
            for (head, _) in fact.ways() {
                if let Some(ids) = self.index.ways.get_mut(&head) {
                    ids.retain(|&id| id < end);
                }
            }
        }
    }
}

// A row seen from one scope. Lines come before conditionals, and rows
// from further out before others.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Seen {
    conditional: bool,
    pub away: bool,
    pub scope: usize,
    pub id: usize,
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

    pub(super) fn rows_at(
        &mut self,
        scope: usize,
        ids: &[usize],
        span: &Span,
    ) -> Result<Vec<Seen>> {
        let mut work = self.work;
        let Some(found) = self.seen(scope, ids, &mut work) else {
            return fail("unsupported", span.clone(), TOO_MUCH);
        };
        self.work = work;
        Ok(found)
    }

    /// Every row that one of these suppositions opens, visible or not.
    pub(super) fn opened_by(&self, heading: &[usize]) -> BTreeSet<usize> {
        let ways = |&id: &usize| self.index.ways.get(&self.facts[id].same);
        heading.iter().filter_map(ways).flatten().copied().collect()
    }

    fn hits(&self, key: &Key<'a>, form: Option<Form>) -> Vec<usize> {
        let hits = self.index.find(key).iter();
        let hits = hits.filter(|hit| form.is_none_or(|form| form == hit.1));
        let mut ids: Vec<_> = hits.map(|hit| hit.0).collect();
        ids.dedup();
        ids
    }

    /// Every row that is this whole formula, visible or not.
    pub(super) fn stating(&self, key: &Key<'a>) -> impl Iterator<Item = usize> {
        let hits = self.index.find(key).iter();
        hits.filter(|hit| hit.1 == Form::Whole).map(|hit| hit.0)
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
}
