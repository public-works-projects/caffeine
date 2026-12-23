//! R-WD-01. Optional source ranges for declaration advice. Keep the same
//! half-open UTF-8 offsets as the ordinary scope index [Wenzel2013PIDE].
use super::{Parser, Pos, Token};
use std::{collections::BTreeMap, ops::Range};

#[derive(Default)]
pub(crate) struct Sites {
    statements: BTreeMap<(usize, usize), Range<usize>>,
    divisions: BTreeMap<usize, usize>,
}

impl Sites {
    pub(crate) fn statement(&self, pos: Pos) -> Option<Range<usize>> {
        self.statements.get(&(pos.line, pos.column)).cloned()
    }

    pub(crate) fn divisions(&self, statement: Range<usize>) -> impl Iterator<Item = Range<usize>> {
        self.divisions
            .range(statement)
            .map(|(&start, &end)| start..end)
    }
}

impl Parser<'_> {
    pub(super) fn record_statement(&mut self, start: Token<'_>) {
        let end = self.last_end();
        if let Some(sites) = &mut self.sites {
            sites
                .statements
                .insert((start.pos.line, start.pos.column), start.start..end);
        }
    }

    pub(super) fn record_division(&mut self, start: usize) {
        let end = self.last_end();
        if let Some(sites) = &mut self.sites {
            sites.divisions.insert(start, end);
        }
    }
}
