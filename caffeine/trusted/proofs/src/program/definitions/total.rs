//! What an author has to show so that the steps of a function leave nothing
//! out. Nobody has to: without that the checker names what is left out.
use super::frame::{order, plain};
use super::gaps::Search;
use super::glue::{Part, whole};
use super::*;
use crate::guard::Guard;
use caffeine_language::read::all;

fn any<'a>(mut lines: Vec<Formula<'a>>) -> Formula<'a> {
    match lines.len() {
        0 => Formula::False,
        1 => lines.remove(0),
        _ => Formula::Or(lines),
    }
}

impl<'a> Search<'_, 'a> {
    // What is to be shown so that these gaps are none: in each, one of the
    // lines that may still apply does.
    pub fn owes(&mut self, work: &mut usize) -> Result<Vec<Part<'a>>> {
        // It must not matter which line comes first in the file.
        self.lines
            .sort_by_cached_key(|line| all(line.guard.clone()).map(|line| order(&line)));
        self.look(work)?;
        let gaps = std::mem::take(&mut self.found);
        let forms = &self.book.signature.forms;
        let mut parts: Vec<Part<'a>> = vec![];
        for gap in gaps {
            let guard = plain(forms, &gap.forms);
            let mut some = vec![];
            for line in &gap.near {
                // It cannot apply here, which the split did not ask.
                if self.exclude(guard.iter().chain(&line.guard), work) {
                    continue;
                }
                let mut line = plain(forms, &line.guard);
                line.retain(|test| !guard.contains(test));
                some.extend(all(line).filter(|line| !some.contains(line)));
            }
            some.sort_by_cached_key(order);
            let claim = any(some);
            let part = Part { guard, claim };
            if !parts.contains(&part) {
                parts.push(part);
            }
        }
        if self.enough(&parts, work).unwrap_or(false) {
            return Ok(parts);
        }
        // Two gaps share a name, or a part would be named where it may be
        // missing. This is longer, and right in any case.
        let (guard, claim) = (vec![], self.whole());
        let parts = vec![Part { guard, claim }];
        match self.enough(&parts, work)? {
            true => Ok(parts),
            false => fail(
                "unsupported",
                self.body.entries[0].span.clone(),
                format!(
                    "The checker cannot say what is to be shown about `{}`. Divide its steps",
                    self.body.name
                ),
            ),
        }
    }

    /// That some step applies: true at once if one has no condition.
    pub fn whole(&self) -> Formula<'a> {
        let forms = &self.book.signature.forms;
        let lines = self.lines.iter().map(|line| all(plain(forms, &line.guard)));
        let Some(mut lines) = lines.collect::<Option<Vec<_>>>() else {
            return Formula::Not(Box::new(Formula::False));
        };
        lines.sort_by_cached_key(order);
        lines.dedup();
        any(lines)
    }

    fn enough(&mut self, parts: &[Part<'a>], work: &mut usize) -> Result<bool> {
        let says = whole(parts);
        let guard = Guard {
            signature: &self.book.signature,
            locals: &self.body.params,
        };
        // By its name in a heading a part would not be asked about.
        if !guard.needs(&says.long(&|_| false)).is_empty() {
            return Ok(false);
        }
        self.facts = vec![says];
        let looked = self.look(work);
        self.facts.clear();
        let left = std::mem::take(&mut self.found);
        looked.map(|()| left.is_empty())
    }

    // Whether these never hold together.
    pub fn exclude<'t>(&self, all: impl Iterator<Item = &'t Formula<'a>>, work: &mut usize) -> bool
    where
        'a: 't,
    {
        let (forms, all) = (&self.book.signature.forms, all.collect::<Vec<_>>());
        let never = ask(&self.body.entries[0].span, work, |work| {
            Core::follows(forms, &all, &Formula::False, work)
        });
        never.unwrap_or(false)
    }
}
