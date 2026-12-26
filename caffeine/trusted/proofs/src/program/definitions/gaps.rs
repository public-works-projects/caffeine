//! Whether every input has an answer. Local derivation: suppose that no line
//! applies. Where that is not impossible, split on the forms of a value that
//! some line asks for, then on a condition that some line has, and ask again.
//! What is left when nothing remains to split is an input without an answer,
//! and the splits on the way there say which.
//! Compare [Maranget2007] §3.1: it proves the split on forms, for patterns
//! alone. Conditions, empty branches and the limit are ours.
use super::agree::apart;
use super::glue::Named;
use super::lines::denied;
use super::*;

// How many forms and conditions are told apart at once.
const DEEP: usize = 12;

// An input without an answer, and whether everything was told apart.
struct Gap<'a> {
    text: String,
    sure: bool,
    // What was supposed there, and the lines that may still apply.
    known: Vec<Formula<'a>>,
    near: Vec<Vec<Formula<'a>>>,
}

struct Search<'s, 'a> {
    book: &'s Book<'a>,
    body: &'s Body<'a>,
    // The conditions of each line.
    lines: Vec<&'s [Formula<'a>]>,
    // What the named proofs say.
    facts: &'s [Formula<'a>],
    // The splits on the way here.
    known: Vec<Formula<'a>>,
    found: Vec<Gap<'a>>,
}

impl<'a> Program<'a> {
    /// What all lines about a function come to. If they are the whole of it, a
    /// case that no line answers must be an empty branch.
    pub(super) fn meaning(
        &self,
        body: &Body<'a>,
        named: &Named<'a>,
        whole: bool,
        work: &mut usize,
    ) -> Result<Meaning<'a>> {
        let lines = body.entries.iter().map(|line| &line.guard[..]);
        let mut search = Search {
            book: &self.book,
            body,
            lines: lines.collect(),
            facts: &named.facts,
            known: vec![],
            found: vec![],
        };
        search.look(work)?;
        let gaps = std::mem::take(&mut search.found);
        if !gaps.is_empty() {
            search.lines.extend(body.open.iter().map(|path| &path[..]));
            search.look(work)?;
        }
        // A case that is surely left out is the better one to name.
        search.found.sort_by_key(|gap| !gap.sure);
        if let [first, rest @ ..] = &search.found[..]
            && whole
        {
            let (name, mut text) = (body.name, first.text.clone());
            let more = rest.iter().filter(|gap| gap.sure).count();
            if more > 0 {
                text += &format!(" and {more} more");
            }
            let show = self.uncovered(body, named, (&first.known, &first.near), work);
            let message = match first.sure {
                true => format!(
                    "`{name}` says nothing about {text}. Every input needs an answer. Add a `def \
                     spec` for it, or leave it open as an empty branch of a `match` or `if`{show}"
                ),
                false => format!(
                    "Too many conditions to see whether `{name}` says something about {text}. Use \
                     `if .. else`, or divide the definition{show}"
                ),
            };
            return fail("invalid", body.entries[0].span.clone(), message);
        }
        // A line whose conditions exclude each other says nothing.
        let (mut by, mut idle) = (vec![], vec![]);
        for line in &body.entries {
            let guard: Vec<_> = line.guard.iter().collect();
            let never = ask(&line.span, work, |work| {
                Core::follows(&self.book.signature.forms, &guard, &Formula::False, work)
            })?;
            let list = if never { &mut idle } else { &mut by };
            if !list.contains(&line.spec) {
                list.push(line.spec);
            }
        }
        idle.retain(|name| !by.contains(name));
        let (gaps, unsure): (Vec<_>, Vec<_>) = gaps.into_iter().partition(|gap| gap.sure);
        let texts = |gaps: Vec<Gap<'a>>| gaps.into_iter().map(|gap| gap.text).collect();
        Ok(Meaning {
            by,
            idle,
            gaps: texts(gaps),
            unsure: texts(unsure),
            proofs: named.specs.clone(),
        })
    }
}

impl<'a> Search<'_, 'a> {
    fn look(&mut self, work: &mut usize) -> Result<()> {
        let forms = &self.book.signature.forms;
        let mut near = self.lines.clone();
        *work = work.saturating_sub(near.len());
        near.retain(|line| !apart(forms, &self.known, line));
        if near.iter().any(|line| line.is_empty()) {
            return Ok(());
        }
        let none = near.iter().filter_map(|line| denied(line));
        let known = self.known.iter().chain(self.facts).cloned();
        let none: Vec<_> = known.chain(none).collect();
        let answered = ask(&self.body.entries[0].span, work, |work| {
            let none: Vec<_> = none.iter().collect();
            Core::follows(forms, &none, &Formula::False, work)
        })?;
        if answered {
            return Ok(());
        }
        let splits = self.split(&near);
        if splits.is_empty() || self.known.len() >= DEEP {
            let (text, sure) = (self.said(), splits.is_empty());
            // Of the cases that were not told apart to the end, one is enough.
            let known = |old: &Gap<'a>| {
                if sure {
                    old.sure && old.text == text
                } else {
                    !old.sure
                }
            };
            if !self.found.iter().any(known) {
                let near = near.iter().map(|line| line.to_vec()).collect();
                let known = self.known.clone();
                self.found.push(Gap {
                    text,
                    sure,
                    known,
                    near,
                });
            }
            return Ok(());
        }
        for case in splits {
            self.known.push(case);
            self.look(work)?;
            self.known.pop();
        }
        Ok(())
    }

    // The next cases to tell apart: the forms of the outermost value that some
    // line asks for, or else a condition and its denial.
    fn split(&self, near: &[&[Formula<'a>]]) -> Vec<Formula<'a>> {
        let signature = &self.book.signature;
        let forms = &signature.forms;
        let (mut values, mut tests) = (vec![], vec![]);
        for part in near.iter().copied().flatten() {
            self.asked(part, &mut values, &mut tests);
        }
        for value in values {
            // A part is there once its whole has the form that it is a part of.
            let there = |whole: &Term<'a>| {
                let form = self.form(whole).and_then(|form| forms.of(form));
                form.is_some_and(|form| form.parts.iter().any(|part| part.0 == value.name))
            };
            let mut whole = value.args.iter().flatten();
            if self.form(&value).is_none()
                && (!forms.is_part(value.name) || whole.all(there))
                && let Some(kind) = signature.kind(&value, &self.body.params)
                && forms.is_kind(kind)
            {
                let cases = forms.of_kind(kind).map(|form| {
                    let whole = Forms::whole(form, &value);
                    Formula::Atomic(Atom::Equal(value.clone(), whole))
                });
                return cases.collect();
            }
        }
        let denial = |test: &Formula<'a>| Formula::Not(Box::new(test.clone()));
        let open =
            |test: &&Formula<'a>| !self.known.contains(test) && !self.known.contains(&denial(test));
        let next = tests.into_iter().find(open);
        next.map_or_else(Vec::new, |test| vec![test.clone(), denial(test)])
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
            let part = value.part(part.0);
            plain &= *arg == part || self.heading(&part, arg, values);
        }
        plain
    }

    // The case that was reached, as `insert(_, Cons(_, _))` if `not Le(a, b)`.
    fn said(&self) -> String {
        let params = self.body.params.iter().map(Parameter::local);
        let mut shown = vec![];
        let args: Vec<_> = params.map(|input| self.shape(&input, &mut shown)).collect();
        let mut text = match args.is_empty() {
            true => format!("`{}`", self.body.name),
            false => format!("`{}({})`", self.body.name, args.join(", ")),
        };
        // A form of another value is a condition too.
        let rest = self.known.iter().filter_map(|known| match known {
            Formula::Atomic(Atom::Equal(value, _)) if shown.contains(value) => None,
            Formula::Atomic(Atom::Equal(value, form)) if self.form(value) == Some(form) => {
                Some(Formula::Atomic(Atom::Is(value.clone(), form.clone())).to_string())
            }
            known => Some(known.to_string()),
        });
        let rest: Vec<_> = rest.collect();
        if !rest.is_empty() {
            text += &format!(" if `{}`", rest.join(" and "));
        }
        text
    }

    fn shape(&self, value: &Term<'a>, shown: &mut Vec<Term<'a>>) -> String {
        let Some(form) = self.form(value) else {
            return "_".into();
        };
        shown.push(value.clone());
        let own = self.book.signature.forms.of(form).expect("a form");
        let parts = own.parts.iter();
        let parts: Vec<_> = parts
            .map(|part| self.shape(&value.part(part.0), shown))
            .collect();
        match form.args.as_deref() {
            Some([]) | None => own.name.into(),
            _ => format!("{}({})", own.name, parts.join(", ")),
        }
    }

    // The form that is supposed for this value here.
    fn form(&self, value: &Term<'a>) -> Option<&Term<'a>> {
        self.known.iter().find_map(|known| match known {
            Formula::Atomic(Atom::Equal(own, form)) if own == value => {
                self.book.signature.forms.of(form).map(|_| form)
            }
            _ => None,
        })
    }
}
