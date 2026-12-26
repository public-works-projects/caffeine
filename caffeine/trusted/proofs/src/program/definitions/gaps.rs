//! Whether every input has an answer. Local derivation: suppose that no line
//! applies. Where that is not impossible, split on the forms of an input, or
//! of a part of one, that some line asks for, and ask again. What is left
//! when no form remains to split has one gap at most: the inputs of these
//! forms for which the conditions of none of its lines hold.
//! Compare [Maranget2007] §3.1, which proves the split on forms, for patterns
//! alone, and §5, algorithm I, which names what is left out. Compare
//! [BouhoulaJacquemard2012] §6.2 for conditions: they too split on forms at the
//! places that the left sides mention, and what is left is that some condition
//! holds. There an induction may show that. Here a condition may use the
//! function itself, and its value is taken to be unknown. So a gap that is
//! named may still be empty. Empty branches and the limits are ours.
use super::agree::apart;
use super::frame::put;
use super::glue::Part;
use super::lines::{conditions, denied};
use super::*;

// How many gaps are told apart by their forms. Those after them share a name.
const GAPS: usize = 200;
// How many splits on forms there are in all, and how deep they go.
const SPLITS: usize = 2000;
const DEEP: usize = 200;
// How many splits on conditions may show that one gap is there.
const TRIES: usize = 256;

/// The inputs of some forms, where none of these lines applies.
pub(super) struct Gap<'s, 'a> {
    pub forms: Vec<Formula<'a>>,
    pub near: Vec<&'s Entry<'a>>,
    // One case in it. None if the search for one had to stop.
    pub case: Option<Vec<Formula<'a>>>,
}

pub(super) struct Search<'s, 'a> {
    pub book: &'s Book<'a>,
    pub body: &'s Body<'a>,
    pub lines: Vec<&'s Entry<'a>>,
    // All functions that some step says something about.
    pub defined: &'s BTreeSet<&'a str>,
    // What is supposed to be shown.
    pub facts: Vec<Formula<'a>>,
    // What the inputs are called, if there are names enough.
    pub inputs: Option<Vec<&'a str>>,
    // The splits on the way here.
    pub known: Vec<Formula<'a>>,
    pub found: Vec<Gap<'s, 'a>>,
    splits: usize,
}

// Whether some input has no answer: this case, none, or it is not known.
enum Settled<'a> {
    Open(Vec<Formula<'a>>),
    Answered,
    Unsure,
}

fn denial<'a>(test: &Formula<'a>) -> Formula<'a> {
    Formula::Not(Box::new(test.clone()))
}

impl<'a> Program<'a> {
    /// What all lines about a function come to. If `proof total` is to show that
    /// no input lacks an answer, what it has to show comes too.
    pub(super) fn meaning(
        &self,
        body: &Body<'a>,
        defined: &BTreeSet<&'a str>,
        work: &mut usize,
    ) -> Result<(Meaning<'a>, Option<Vec<Part<'a>>>)> {
        let inputs = self.inputs_named(body);
        let params = inputs.clone().unwrap_or_else(|| body.params.clone());
        let mut search = Search {
            book: &self.book,
            body,
            lines: body.entries.iter().collect(),
            defined,
            facts: vec![],
            inputs: inputs.map(|all| all.iter().map(|one| one.name).collect()),
            known: vec![],
            found: vec![],
            splits: 0,
        };
        search.look(work)?;
        let left = !search.found.is_empty();
        let covers = (!left).then(|| Definition {
            says: search.whole().map(&mut |term| put(term, body, &params)),
            params,
            span: body.entries[0].span.clone(),
        });
        let (gaps, unsure) = search.named(work);
        let stated = self.glue.contains_key(&(body.name, true));
        let mut total = None;
        if stated {
            total = Some(match left {
                true => search.owes(work)?,
                false => vec![],
            });
        }
        // A line whose conditions exclude each other says nothing.
        let (mut by, mut idle) = (vec![], vec![]);
        for line in &body.entries {
            let guard: Vec<_> = line.guard.iter().collect();
            let asked = (&line.span, &mut *work);
            let never = self
                .book
                .follows(&body.params, &guard, &Formula::False, asked)?;
            let list = if never { &mut idle } else { &mut by };
            if !list.contains(&line.spec) {
                list.push(line.spec);
            }
        }
        idle.retain(|name| !by.contains(name));
        let meaning = Meaning {
            by,
            idle,
            gaps,
            unsure,
            valid: BTreeSet::new(),
            total: None,
            covers,
            spare: vec![],
        };
        Ok((meaning, total))
    }
}

impl<'s, 'a> Search<'s, 'a> {
    /// Find all gaps.
    pub fn look(&mut self, work: &mut usize) -> Result<()> {
        let near = self.near(&self.lines, work);
        if near.iter().any(|line| line.guard.is_empty()) || self.never(&near, work)? {
            return Ok(());
        }
        let cases = self.split(&near, false);
        let more = self.found.len() < GAPS && self.splits < SPLITS && self.known.len() < DEEP;
        if more && !cases.is_empty() {
            self.splits += 1;
            for case in cases {
                self.known.push(case);
                self.look(work)?;
                self.known.pop();
            }
            return Ok(());
        }
        let case = match self.settle(&near, &mut TRIES.clone(), work)? {
            Settled::Answered => return Ok(()),
            Settled::Open(case) => Some(case),
            Settled::Unsure => None,
        };
        self.found.push(Gap {
            forms: self.known.clone(),
            near,
            case,
        });
        Ok(())
    }

    // Look for one case in which no line applies.
    fn settle(
        &mut self,
        near: &[&'s Entry<'a>],
        tries: &mut usize,
        work: &mut usize,
    ) -> Result<Settled<'a>> {
        let near = self.near(near, work);
        if self.never(&near, work)? {
            return Ok(Settled::Answered);
        }
        let cases = self.split(&near, true);
        if cases.is_empty() {
            return Ok(Settled::Open(self.known.clone()));
        }
        let mut settled = Settled::Answered;
        for case in cases {
            let Some(left) = tries.checked_sub(1) else {
                return Ok(Settled::Unsure);
            };
            *tries = left;
            self.known.push(case);
            let found = self.settle(&near, tries, work);
            self.known.pop();
            match found? {
                Settled::Answered => (),
                Settled::Unsure => settled = Settled::Unsure,
                open => return Ok(open),
            }
        }
        Ok(settled)
    }

    // The lines that may still apply here. One is out for sure if a form or a
    // condition of its own is denied.
    fn near(&self, lines: &[&'s Entry<'a>], work: &mut usize) -> Vec<&'s Entry<'a>> {
        *work = work.saturating_sub(lines.len());
        let forms = &self.book.signature.forms;
        let mut near = lines.to_vec();
        near.retain(|line| {
            let mut tests = conditions(&line.guard).into_iter();
            !apart(forms, &self.known, &line.guard)
                && !tests.any(|test| self.known.contains(&denial(test)))
        });
        near
    }

    // Whether it cannot be that no line applies here.
    fn never(&self, near: &[&Entry<'a>], work: &mut usize) -> Result<bool> {
        let none = near.iter().filter_map(|line| denied(&line.guard));
        let known = self.known.iter().chain(&self.facts).cloned();
        let none: Vec<_> = known.chain(none).collect();
        let none: Vec<_> = none.iter().collect();
        let asked = (&self.body.entries[0].span, work);
        self.book
            .follows(&self.body.params, &none, &Formula::False, asked)
    }

    // The next cases to tell apart: the forms of the outermost value that some
    // line asks for. To `settle` a gap also those of values that are no part
    // of an input, and then a condition and its denial.
    fn split(&self, near: &[&Entry<'a>], settle: bool) -> Vec<Formula<'a>> {
        let signature = &self.book.signature;
        let forms = &signature.forms;
        let (mut values, mut tests) = (vec![], vec![]);
        for part in near.iter().flat_map(|line| &line.guard) {
            self.asked(part, &mut values, &mut tests);
        }
        for value in values {
            if (settle || self.of_input(&value))
                && self.form(&value).is_none()
                && self.there(&value)
                && let Some(kind) = signature.kind(&value, &self.body.params)
                && forms.is_kind(&kind)
            {
                let cases = forms.of_kind(&kind).map(|form| {
                    let whole = Forms::whole(form, &value);
                    Formula::Atomic(Atom::Equal(value.clone(), whole))
                });
                return cases.collect();
            }
        }
        let open =
            |test: &&Formula<'a>| !self.known.contains(test) && !self.known.contains(&denial(test));
        let next = tests.into_iter().filter(|_| settle).find(open);
        next.map_or_else(Vec::new, |test| vec![denial(test), test.clone()])
    }

    // An input, or a part of one.
    pub fn of_input(&self, value: &Term<'a>) -> bool {
        match value.args.as_deref() {
            None => true,
            Some([whole]) => {
                self.book.signature.forms.is_part(value.name.text()) && self.of_input(whole)
            }
            Some(_) => false,
        }
    }

    // A part is there once its whole has the form that it is a part of.
    pub fn there(&self, value: &Term<'a>) -> bool {
        let forms = &self.book.signature.forms;
        value.args.iter().flatten().all(|arg| {
            let form = self.form(arg).and_then(|form| forms.of(form));
            let has = form.is_some_and(|form| form.parts.iter().any(|part| part.0 == value.name));
            (has || !forms.is_part(value.name.text())) && self.there(arg)
        })
    }

    // The values whose forms a condition asks for, and the other conditions
    // that it is made of.
    fn asked<'f>(
        &self,
        formula: &'f Formula<'a>,
        values: &mut Vec<Term<'a>>,
        tests: &mut Vec<&'f Formula<'a>>,
    ) {
        match formula {
            Formula::False => (),
            Formula::Not(inner) => self.asked(inner, values, tests),
            Formula::And(parts) | Formula::Or(parts) => {
                for part in parts {
                    self.asked(part, values, tests);
                }
            }
            Formula::Implies(one, other) | Formula::Iff(one, other) => {
                self.asked(one, values, tests);
                self.asked(other, values, tests);
            }
            Formula::Atomic(Atom::Is(value, _)) => values.push(value.clone()),
            Formula::Atomic(Atom::Equal(value, form)) => {
                if !self.heading(value, form, values) {
                    tests.push(formula);
                }
            }
            Formula::Atomic(Atom::Predicate(_)) => tests.push(formula),
        }
    }

    // Whether `value = form` asks for nothing but forms, as a heading does.
    // The values it asks about are added, the outermost first.
    fn heading(&self, value: &Term<'a>, form: &Term<'a>, values: &mut Vec<Term<'a>>) -> bool {
        let Some(own) = self.book.signature.forms.of(form) else {
            return false;
        };
        values.push(value.clone());
        let parts = form.args.iter().flatten().zip(&own.parts);
        let mut plain = true;
        for (arg, part) in parts {
            let part = value.part(&part.0);
            plain &= *arg == part || self.heading(&part, arg, values);
        }
        plain
    }

    // The form that is supposed for this value here.
    pub fn form(&self, value: &Term<'a>) -> Option<&Term<'a>> {
        self.known.iter().find_map(|known| match known {
            Formula::Atomic(Atom::Equal(own, form)) if own == value => {
                self.book.signature.forms.of(form).map(|_| form)
            }
            _ => None,
        })
    }
}
