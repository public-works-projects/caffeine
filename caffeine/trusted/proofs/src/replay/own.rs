//! `decreases ..` gives a proof one more rule until it closes: whatever is
//! smaller than what the proof was given has the statement, with its
//! conditions. [Leino2012Induction] §2.0, formula (3), and §5: the statement
//! may be used at smaller values. Adapted: the author writes each use and
//! the checker only compares sizes. No instance is guessed.
//! Local derivation: the comparison finds equations and tests that make the
//! values smaller. The rule is "these imply the statement there". So the
//! judge forces them like every condition, and the rule is true at every
//! place, also outside the branch where the comparison was made.
use super::judge::LINE;
use super::*;
use crate::measure::{Falls, Measure, Relation, hint, put_in, unshown};
use caffeine_propagator::Sizes;

/// A coming use that the author wants to see compared.
pub struct Awaited<'a> {
    pub call: Term<'a>,
    pub span: Span,
    pub answer: std::result::Result<(), String>,
}

type Table = Vec<Vec<Relation>>;

impl<'a> Proof<'a> {
    /// A use of the statement itself: what it says there, and the rule.
    pub(super) fn itself(
        &mut self,
        book: &Book<'a>,
        (call, claim): (&Term<'a>, &Formula<'a>),
        span: &Span,
        fuel: &mut usize,
    ) -> Result<(Formula<'a>, Formula<'a>)> {
        let says = self.instance(book, call, span, fuel)?;
        let mut work = LINE;
        let mut found = self.smaller(book, (call, None), span, &mut work)?;
        // What the line supposes counts as for the condition of any rule.
        if found.iter().all(std::result::Result::is_err) {
            for part in claim.parts() {
                found.extend(self.smaller(book, (call, Some(part)), span, &mut work)?);
            }
        }
        self.charge(LINE - work, span)?;
        let mut because: Vec<Formula> = vec![];
        let mut failed = None;
        for one in found {
            match one {
                Ok(parts) if parts.is_empty() => return Ok((says.clone(), says)),
                Ok(mut parts) => {
                    let all = match parts.len() {
                        1 => parts.remove(0),
                        _ => Formula::And(parts),
                    };
                    if !because.contains(&all) {
                        because.push(all);
                    }
                }
                Err(message) => _ = failed.get_or_insert(message),
            }
        }
        let because = match because.len() {
            0 => return fail("open", span.clone(), failed.unwrap_or_default()),
            1 => because.remove(0),
            _ => Formula::Or(because),
        };
        let rule = Formula::Implies(Box::new(because), Box::new(says.clone()));
        Ok((says, rule))
    }

    // On each open path, why this use gets smaller, or a message. The
    // outermost place that says so gives the reason.
    fn smaller(
        &mut self,
        book: &Book<'a>,
        (call, claim): (&Term<'a>, Option<&Formula<'a>>),
        span: &Span,
        work: &mut usize,
    ) -> Result<Vec<std::result::Result<Vec<Formula<'a>>, String>>> {
        let group = self.uses.as_ref().map(|uses| &uses.group);
        let own = group.and_then(|group| group.get(self.name));
        let used = group.and_then(|group| group.get(call.name.text()));
        let (Some(own), Some(used)) = (own, used) else {
            let message = format!("`{}` uses itself, and has no `decreases`", self.name);
            return fail("invalid", span.clone(), message);
        };
        let (own, used) = (own.clone(), used.clone());
        let mut found = vec![];
        for leaf in self.leaves() {
            let mut path = vec![leaf];
            while let Some(outer) = self.scopes[path[path.len() - 1]].parent {
                path.push(outer);
            }
            let mut facts = vec![];
            if !own.terms.is_empty() {
                facts = self.comparisons(leaf, span)?;
                facts.extend(supposed(claim));
            }
            let mut answer = Err(String::new());
            for &place in path.iter().rev() {
                answer =
                    self.at_place(book, (call, claim), (&own, &used), (place, &facts), work)?;
                if answer.is_ok() {
                    break;
                }
            }
            found.push(answer);
        }
        Ok(found)
    }

    fn at_place(
        &mut self,
        book: &Book<'a>,
        (call, claim): (&Term<'a>, Option<&Formula<'a>>),
        (own, used): (&Measure<'a>, &Measure<'a>),
        (place, facts): (usize, &[Formula<'a>]),
        work: &mut usize,
    ) -> Result<std::result::Result<Vec<Formula<'a>>, String>> {
        let params = &book.specs[self.name].params;
        let given: Vec<_> = params.iter().map(Parameter::local).collect();
        let ask = Sizes {
            args: call.args.as_deref().unwrap_or_default(),
            given: &given,
            kind: &|term| book.signature.kind(term, params),
            claim,
        };
        let sizes = self.with_core(|_, core| core.sizes(place, &ask, work));
        let Ok(mut sizes) = sizes else {
            let message = Self::limit(&self.core, "Comparison work limit exceeded");
            return fail("unsupported", self.span.clone(), message);
        };
        let mut table: Table = sizes
            .iter()
            .map(|row| row.iter().map(|cell| cell.relation).collect())
            .collect();
        let new = put_in(
            &used.terms,
            &book.specs[call.name.text()].params,
            call,
            &self.span,
        )?;
        let whole = |term: &Term<'a>| {
            book.signature
                .kind(term, params)
                .is_some_and(|kind| kind.is_whole())
        };
        let old = (new.as_slice(), own.terms.as_slice());
        let Ok(falls) = Falls::add((&mut table, params.len()), old, facts, &whole, work) else {
            let message = "Comparison work limit exceeded";
            return fail("unsupported", self.span.clone(), message);
        };
        let Some(pairs) = own.decreases(used, &table) else {
            let mut message = unshown(&call.to_string());
            if let Some((new, old)) = own.failed(used, &table)
                && let Err(why) = &falls.cells[new][old]
            {
                message = format!("`{call}` needs {why}");
            } else if !own.terms.is_empty() && call.name.text() == self.name {
                message = format!("`{call}` needs something smaller than what it was given");
            } else if call.name.text() == self.name {
                let sized = (0..params.len()).filter(|&at| self.forms.is_kind(&params[at].sort));
                message += &hint(params, &sized.collect::<Vec<_>>(), &table);
            } else if let Some(way) = self
                .uses
                .as_ref()
                .and_then(|u| u.ways.get(call.name.text()))
            {
                message += &format!(". They use each other: {way}");
            }
            return Ok(Err(message));
        };
        let mut because = vec![];
        for (row, column) in pairs {
            let parts = match row.checked_sub(sizes.len()) {
                Some(row) => falls.cells[row][column - params.len()]
                    .clone()
                    .unwrap_or_default(),
                None => std::mem::take(&mut sizes[row][column].because),
            };
            for part in parts {
                if !because.contains(&part) {
                    because.push(part);
                }
            }
        }
        Ok(Ok(because))
    }

    /// `terminates s(..)`. It never stops a proof: the use itself decides.
    pub fn await_use(&mut self, book: &Book<'a>, call: Term<'a>, span: Span) -> Result<()> {
        let Some(spec) = book.specs.get(call.name.text()) else {
            let message = format!("No statement has the name `{}`", call.name);
            return fail("invalid", span, message);
        };
        let args = call.args.as_deref().unwrap_or_default();
        arity(&call, args.len(), spec.params.len(), &span)?;
        for (param, arg) in spec.params.iter().zip(args) {
            let locals = &book.specs[self.name].params;
            book.signature
                .check(arg, locals, Some(&param.sort), &span)?;
        }
        let own = &self.name;
        let group = self.uses.as_ref().map(|uses| &uses.group);
        let answer = if group.is_none_or(|group| !group.contains_key(call.name.text())) {
            let message = match call.name.text() == *own {
                true => format!("`{own}` has no `decreases`, so nothing is compared"),
                false => format!("Nothing to show: this is not a use of `{own}` itself"),
            };
            Err(message)
        } else {
            let before = self.work.min(LINE);
            let mut work = before;
            let found = self.smaller(book, (&call, None), &span, &mut work);
            self.work = self.work.saturating_sub(before - work);
            match found {
                Ok(paths) => paths.into_iter().try_for_each(|path| path.map(|_| ())),
                Err(error) => Err(error.message),
            }
        };
        self.awaited.push(Awaited { call, span, answer });
        Ok(())
    }
}

// What the line itself supposes, as in `F by s(..)` where F is `A implies B`.
fn supposed<'a>(claim: Option<&Formula<'a>>) -> Vec<Formula<'a>> {
    match claim {
        Some(Formula::Implies(head, _)) => head.parts().into_iter().cloned().collect(),
        _ => vec![],
    }
}
