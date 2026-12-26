//! What an author has to show so that the steps of a function leave nothing
//! out. Nobody has to: without that the checker names what is left out.
use super::frame::{doubtful, order, plain};
use super::gaps::Search;
use super::glue::{Part, whole};
use super::*;
use crate::guard::Guard;
use caffeine_language::read::all;

impl<'a> Search<'_, 'a> {
    // What is to be shown so that these gaps are none: in each, one of the
    // lines that may still apply does.
    pub fn owes(&mut self, work: &mut usize) -> Result<Vec<Part<'a>>> {
        // It must not matter which line comes first in the file.
        self.lines
            .sort_by_cached_key(|line| all(line.to_vec()).map(|line| order(&line)));
        self.look(work)?;
        let gaps = std::mem::take(&mut self.found);
        let forms = &self.book.signature.forms;
        let any = |lines: Vec<Formula<'a>>| match lines.len() {
            0 => Formula::False,
            1 => lines.into_iter().next().expect("one"),
            _ => Formula::Or(lines),
        };
        let mut parts: Vec<Part<'a>> = vec![];
        for gap in gaps {
            let mut guard = plain(forms, &gap.known);
            guard.retain(|test| !doubtful(std::slice::from_ref(test)));
            let mut some = vec![];
            for line in &gap.near {
                // It cannot apply here, which the split did not ask.
                if self.exclude(guard.iter().chain(line), work) {
                    continue;
                }
                let mut line = plain(forms, line);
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
        // Not every gap was kept, or a part would be named where it may be
        // missing. This is longer, and right in any case.
        let lines = self.lines.iter();
        let mut lines: Vec<_> = lines.filter_map(|line| all(plain(forms, *line))).collect();
        lines.sort_by_cached_key(order);
        let (guard, claim) = (vec![], any(lines));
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
