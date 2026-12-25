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
use crate::core::Sizes;
use crate::measure::{Measure, Relation, hint, unshown};

/// A coming use that the author wants to see compared.
pub(crate) struct Awaited<'a> {
    pub call: Term<'a>,
    pub span: Span,
    frame: usize,
    /// None as long as its branch is open.
    pub answer: Option<std::result::Result<(), String>>,
}

type Table = Vec<Vec<Relation>>;

impl<'a> Proof<'a> {
    /// A use of the statement itself: what it says there, and the rule.
    pub(super) fn itself(
        &mut self,
        book: &Book<'a>,
        call: &Term<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<(Formula<'a>, Formula<'a>)> {
        let says = self.instance(book, call, span, fuel)?;
        let mut work = LINE;
        let found = self.smaller(book, call, span, &mut work)?;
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
        if call.name != self.name {
            self.dependencies.insert(book.specs[call.name].name);
        }
        let because = match because.len() {
            0 => return fail("open", span.clone(), failed.expect("an open path")),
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
        call: &Term<'a>,
        span: &Span,
        work: &mut usize,
    ) -> Result<Vec<std::result::Result<Vec<Formula<'a>>, String>>> {
        let group = self.uses.as_ref().map(|uses| &uses.group);
        let own = group.and_then(|group| group.get(self.name));
        let used = group.and_then(|group| group.get(call.name));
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
            let mut answer = Err(String::new());
            for &place in path.iter().rev() {
                answer = self.at_place(book, call, (&own, &used), place, work)?;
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
        call: &Term<'a>,
        (own, used): (&Measure, &Measure),
        place: usize,
        work: &mut usize,
    ) -> Result<std::result::Result<Vec<Formula<'a>>, String>> {
        let params = &book.specs[self.name].params;
        let given: Vec<_> = params.iter().map(Parameter::local).collect();
        let ask = Sizes {
            args: call.args.as_deref().unwrap_or_default(),
            given: &given,
            kind: &|term| book.signature.kind(term, params),
        };
        let sizes = self.with_core(|_, core| core.sizes(place, &ask, work));
        let mut sizes = sizes.map_err(|_| self.exhausted(&self.core))?;
        let table: Table = sizes
            .iter()
            .map(|row| row.iter().map(|cell| cell.relation).collect())
            .collect();
        let Some(pairs) = own.decreases(used, &table) else {
            let mut message = unshown(&call.to_string());
            if call.name == self.name {
                let sized = (0..params.len()).filter(|&at| self.forms.is_kind(params[at].sort));
                message += &hint(params, &sized.collect::<Vec<_>>(), &table);
            } else if let Some(uses) = &self.uses {
                message += &format!(". They use each other: {}", uses.ways[call.name]);
            }
            return Ok(Err(message));
        };
        let mut because = vec![];
        for (row, column) in pairs {
            for part in std::mem::take(&mut sizes[row][column].because) {
                if !because.contains(&part) {
                    because.push(part);
                }
            }
        }
        Ok(Ok(because))
    }

    /// `terminates s(..)`. It never stops a proof: the use itself decides.
    pub(crate) fn await_use(&mut self, book: &Book<'a>, call: Term<'a>, span: Span) -> Result<()> {
        let Some(spec) = book.specs.get(call.name) else {
            let message = format!("No statement has the name `{}`", call.name);
            return fail("invalid", span, message);
        };
        let args = call.args.as_deref().unwrap_or_default();
        arity(&call, args.len(), spec.params.len(), &span)?;
        for (param, arg) in spec.params.iter().zip(args) {
            let locals = &book.specs[self.name].params;
            book.signature.check(arg, locals, Some(param.sort), &span)?;
        }
        let own = &self.name;
        let group = self.uses.as_ref().map(|uses| &uses.group);
        let answer = if group.is_none_or(|group| !group.contains_key(call.name)) {
            let message = match call.name == *own {
                true => format!("`{own}` has no `decreases`, so nothing is compared"),
                false => format!("Nothing to show: this is not a use of `{own}` itself"),
            };
            Some(Err(message))
        } else {
            None
        };
        self.awaited.push(Awaited {
            call,
            span,
            frame: self.active,
            answer,
        });
        Ok(())
    }

    /// Answer what this brace still waits for. It is only shown, so it
    /// spends work of its own.
    pub(crate) fn settle_uses(&mut self, book: &Book<'a>) {
        for at in 0..self.awaited.len() {
            let one = &self.awaited[at];
            if one.answer.is_some() || one.frame != self.active {
                continue;
            }
            let (call, span) = (one.call.clone(), one.span.clone());
            let before = self.lifting.min(LINE);
            let mut work = before;
            let found = self.smaller(book, &call, &span, &mut work);
            self.lifting -= before - work;
            self.awaited[at].answer = Some(match found {
                Ok(paths) => paths.into_iter().try_for_each(|path| path.map(|_| ())),
                Err(error) => Err(error.message),
            });
        }
    }
}
