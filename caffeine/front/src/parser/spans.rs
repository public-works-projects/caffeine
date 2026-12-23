//! [Wenzel2013PIDE] M. Wenzel, PIDE as front-end technology for Coq, p. 3.
//! Keep one UTF-8 byte coordinate system across the editor boundary.
//! Compare [LeanGoalsAt435], Lean 4.35 InfoTree.goalsAt?. Explicit arm
//! boundaries select the incoming state throughout a proof statement.
//! Byte ranges for authored proof scopes and statement diagnostics.
use caffeine_kernel::syntax::Pos;
use std::{collections::BTreeMap, ops::Range};

use super::{Parser, Token, offers::SearchHistory};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SourcePoint {
    pub theorem: String,
    /// Zero-based constructor arm indices from the root.
    pub path: Vec<usize>,
    /// Proof lines whose last token ends at or before the cursor.
    pub lines: usize,
    pub closed: bool,
    /// The cursor is in the parent scope following its split's closing brace.
    pub after_split: bool,
    /// The enclosing proof or innermost arm, including its header and closing brace.
    pub scope_span: Range<usize>,
    /// The active token range, or the cursor's zero-width range between statements.
    pub span: Range<usize>,
    pub allows: Vec<(String, Range<usize>)>,
}

#[derive(Debug, Default)]
pub(super) struct SourceIndex {
    proofs: Vec<(String, ScopeSpans)>,
    by_name: BTreeMap<String, usize>,
    premises: BTreeMap<String, BTreeMap<String, Range<usize>>>,
    goals: BTreeMap<String, Range<usize>>,
    parameters: BTreeMap<String, Vec<Range<usize>>>,
    uses: BTreeMap<usize, UseSite>,
    use_positions: BTreeMap<(usize, usize), usize>,
    continuation_bytes: Vec<usize>,
}

#[derive(Debug)]
struct UseSite {
    head: String,
    args: Vec<Range<usize>>,
    witnesses: Vec<Range<usize>>,
}

#[derive(Debug, Default)]
pub(super) struct ScopeSpans {
    pub range: Range<usize>,
    pub header: Option<Range<usize>>,
    pub fields: Vec<Range<usize>>,
    pub case: Option<String>,
    pub search: SearchHistory,
    pub lines: Vec<Range<usize>>,
    pub close: Option<Range<usize>>,
    pub arms: Vec<ScopeSpans>,
    pub guards: Vec<Range<usize>>,
    pub split_end: Option<usize>,
}

impl Parser<'_> {
    pub(super) fn last_end(&self) -> usize {
        self.tokens[self.index - 1].end
    }
}

impl SourceIndex {
    pub fn finish(&mut self, text: &str) {
        if self.proofs.is_empty() {
            return;
        }
        self.proofs.sort_by_key(|(_, scope)| scope.range.start);
        self.by_name = self
            .proofs
            .iter()
            .enumerate()
            .map(|(index, (name, _))| (name.clone(), index))
            .collect();
        self.continuation_bytes = text
            .bytes()
            .enumerate()
            .filter_map(|(index, byte)| (byte & 0xc0 == 0x80).then_some(index))
            .collect();
    }

    pub fn add_proof(&mut self, name: String, scope: ScopeSpans) {
        self.proofs.push((name, scope));
    }

    pub fn add_premise(&mut self, theorem: &str, label: &str, span: Range<usize>) {
        self.premises
            .entry(theorem.to_owned())
            .or_default()
            .entry(label.to_owned())
            .or_insert(span);
    }

    pub fn promote_goal(&mut self, theorem: &str, label: &str) {
        if let Some(span) = self.premises.get_mut(theorem).and_then(|p| p.remove(label)) {
            self.add_goal(theorem, span);
        }
    }

    pub fn add_goal(&mut self, theorem: &str, span: Range<usize>) {
        self.goals.insert(theorem.to_owned(), span);
    }

    pub fn premise(&self, theorem: &str, label: &str) -> Option<Range<usize>> {
        self.premises.get(theorem)?.get(label).cloned()
    }

    pub fn add_parameter(&mut self, spec: &str, name: Range<usize>) {
        self.parameters.entry(spec.into()).or_default().push(name);
    }

    pub fn add_use(
        &mut self,
        start: usize,
        head: String,
        args: Vec<Range<usize>>,
        witnesses: Vec<Range<usize>>,
    ) {
        self.uses.insert(
            start,
            UseSite {
                head,
                args,
                witnesses,
            },
        );
    }

    pub fn use_site(&self, start: usize) -> Option<(&str, &[Range<usize>])> {
        let site = self.uses.get(&start)?;
        Some((&site.head, &site.args))
    }

    pub fn index_uses(&mut self, tokens: &[Token<'_>]) {
        if self.uses.is_empty() {
            return;
        }
        for token in tokens {
            if self.uses.contains_key(&token.start) {
                self.use_positions
                    .insert((token.pos.line, token.pos.column), token.start);
            }
        }
    }

    pub fn scope(&self, theorem: &str, path: &[usize]) -> Option<&ScopeSpans> {
        let mut scope = &self.proofs.get(*self.by_name.get(theorem)?)?.1;
        for &index in path {
            scope = scope.arms.get(index)?;
        }
        Some(scope)
    }

    pub fn search_events(&self, theorem: &str, case: Option<&str>) -> Vec<(Pos, Option<String>)> {
        let Some(root) = self.scope(theorem, &[]) else {
            return Vec::new();
        };
        let arm = case.and_then(|name| {
            root.arms
                .iter()
                .find(|arm| arm.case.as_deref() == Some(name))
        });
        root.search
            .written()
            .chain(arm.into_iter().flat_map(|arm| arm.search.written()))
            .collect()
    }

    pub fn point(&self, offset: usize) -> Option<SourcePoint> {
        if self.continuation_bytes.binary_search(&offset).is_ok() {
            return None;
        }
        let index = self
            .proofs
            .partition_point(|(_, scope)| scope.range.start <= offset);
        let (theorem, root) = self.proofs.get(index.checked_sub(1)?)?;
        if !root.range.contains(&offset) {
            return None;
        }
        let mut scope = root;
        let mut path = Vec::new();
        let mut allows = Vec::new();
        loop {
            let completed = scope.search.complete_at(offset);
            scope.search.resolve(completed, &mut allows);
            let Some((index, arm)) = scope.arm_at(offset) else {
                let lines = scope.lines.partition_point(|span| span.end <= offset);
                return Some(SourcePoint {
                    theorem: theorem.clone(),
                    path,
                    lines,
                    closed: scope.closed_at(offset),
                    after_split: scope.split_end.is_some_and(|end| end <= offset),
                    scope_span: scope.range.clone(),
                    span: scope.active_span(offset, lines, completed),
                    allows,
                });
            };
            path.push(index);
            scope = arm;
        }
    }
}

impl ScopeSpans {
    fn arm_at(&self, offset: usize) -> Option<(usize, &Self)> {
        let index = self
            .arms
            .partition_point(|arm| arm.range.start <= offset)
            .checked_sub(1)?;
        let arm = &self.arms[index];
        arm.range.contains(&offset).then_some((index, arm))
    }

    fn closed_at(&self, offset: usize) -> bool {
        self.close.as_ref().is_some_and(|span| span.end <= offset)
    }

    fn active_span(&self, offset: usize, lines: usize, search: usize) -> Range<usize> {
        self.lines
            .get(lines)
            .into_iter()
            .chain(self.search.span(search))
            .chain(self.close.as_ref())
            .chain(self.header.as_ref())
            .find(|span| span.contains(&offset))
            .cloned()
            .unwrap_or(offset..offset)
    }
}

impl super::Document {
    pub(crate) fn goal_span(&self, theorem: &str) -> Option<Range<usize>> {
        self.source_index.goals.get(theorem).cloned()
    }

    pub(crate) fn checkpoint_span(
        &self,
        theorem: &str,
        case: Option<&str>,
        check: usize,
    ) -> Option<Range<usize>> {
        self.slots
            .iter()
            .find(|slot| {
                slot.theorem == theorem && slot.case.as_deref() == case && slot.check == Some(check)
            })
            .map(|slot| slot.body_start..slot.body_end)
    }

    pub(crate) fn use_span(&self, pos: Pos) -> Option<Range<usize>> {
        let start = *self
            .source_index
            .use_positions
            .get(&(pos.line, pos.column))?;
        // A use of a defined function elaborates to its equation name.
        // The exact authored use token identifies either spelling.
        self.use_site(start)?;
        let span = self.point_at(start)?.span;
        (span.start == start && !span.is_empty()).then_some(span)
    }

    /// Only the kernel decides which names are visible. Associate its locals
    /// with the authored binders on this path, including successful use lines.
    pub(crate) fn binding_spans<'s>(
        &self,
        source: &'s str,
        point: &SourcePoint,
        uses: impl Iterator<Item = usize>,
    ) -> BTreeMap<&'s str, Range<usize>> {
        let index = &self.source_index;
        let mut spans = BTreeMap::new();
        let mut collect = |names: &[Range<usize>]| {
            for name in names {
                spans.insert(&source[name.clone()], name.clone());
            }
        };
        if let Some(names) = index.parameters.get(&point.theorem) {
            collect(names);
        }
        for depth in 1..=point.path.len() {
            if let Some(arm) = index.scope(&point.theorem, &point.path[..depth]) {
                collect(&arm.fields);
            }
        }
        for start in uses {
            if let Some(site) = index.uses.get(&start) {
                collect(&site.witnesses);
            }
        }
        spans
    }
}
