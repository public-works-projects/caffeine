//! Whether every input has an answer. Local derivation: suppose that no line
//! applies. Where that is not impossible, split on the forms of a value that
//! some line asks for, then on a condition that some line has, and ask again.
//! What is left when nothing remains to split is an input without an answer,
//! and the splits on the way there say which.
//! Compare [Maranget2007] §3.1: it proves the split on forms, for patterns
//! alone. Conditions, empty branches and the limit are ours.
use super::agree::apart;
use super::glue::Part;
use super::lines::denied;
use super::*;

// How many forms and conditions are told apart at once.
const DEEP: usize = 12;

// An input without an answer, and whether everything was told apart.
pub(super) struct Gap<'a> {
    pub text: String,
    pub sure: bool,
    // What was supposed there, and the lines that may still apply.
    pub known: Vec<Formula<'a>>,
    pub near: Vec<Vec<Formula<'a>>>,
}

pub(super) struct Search<'s, 'a> {
    pub book: &'s Book<'a>,
    pub body: &'s Body<'a>,
    // The conditions of each line.
    pub lines: Vec<&'s [Formula<'a>]>,
    // What is supposed to be shown.
    pub facts: Vec<Formula<'a>>,
    // The splits on the way here.
    known: Vec<Formula<'a>>,
    pub found: Vec<Gap<'a>>,
}

impl<'a> Program<'a> {
    /// What all lines about a function come to. If `proof total` is to show that
    /// no input lacks an answer, what it has to show comes too.
    pub(super) fn meaning(
        &self,
        body: &Body<'a>,
        work: &mut usize,
    ) -> Result<(Meaning<'a>, Option<Vec<Part<'a>>>)> {
        let lines = body.entries.iter().map(|line| &line.guard[..]);
        let mut search = Search {
            book: &self.book,
            body,
            lines: lines.collect(),
            facts: vec![],
            known: vec![],
            found: vec![],
        };
        search.look(work)?;
        let gaps = std::mem::take(&mut search.found);
        let left = !gaps.is_empty();
        let (gaps, unsure) = search.named(gaps, work);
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
            let never = ask(&line.span, work, |work| {
                Core::follows(&self.book.signature.forms, &guard, &Formula::False, work)
            })?;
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
            spare: vec![],
        };
        Ok((meaning, total))
    }
}

impl<'a> Search<'_, 'a> {
    // All gaps by name, and then what is perhaps one. A condition goes if the
    // rest is a gap without it, so that few names say them all.
    fn named(&mut self, gaps: Vec<Gap<'a>>, work: &mut usize) -> (Vec<String>, Vec<String>) {
        let (mut sure, mut unsure) = (vec![], vec![]);
        for gap in gaps {
            if !gap.sure {
                unsure.push(gap.text);
                continue;
            }
            self.known = gap.known;
            for at in (0..self.known.len()).rev() {
                if matches!(self.known[at], Formula::Atomic(Atom::Equal(..))) {
                    continue;
                }
                let test = self.known.remove(at);
                let open =
                    |line: &&[Formula<'a>]| self.exclude(self.known.iter().chain(*line), work);
                if !self.lines.iter().all(open) {
                    self.known.insert(at, test);
                }
            }
            let text = self.said();
            if !sure.contains(&text) {
                sure.push(text);
            }
            self.known.clear();
        }
        (sure, unsure)
    }

    pub fn look(&mut self, work: &mut usize) -> Result<()> {
        let forms = &self.book.signature.forms;
        let mut near = self.lines.clone();
        *work = work.saturating_sub(near.len());
        near.retain(|line| !apart(forms, &self.known, line));
        if near.iter().any(|line| line.is_empty()) {
            return Ok(());
        }
        let none = near.iter().filter_map(|line| denied(line));
        let known = self.known.iter().chain(&self.facts).cloned();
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
            if self.form(&value).is_none()
                && self.there(&value)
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

    // A part is there once its whole has the form that it is a part of.
    fn there(&self, value: &Term<'a>) -> bool {
        let forms = &self.book.signature.forms;
        value.args.iter().flatten().all(|arg| {
            let form = self.form(arg).and_then(|form| forms.of(form));
            let has = form.is_some_and(|form| form.parts.iter().any(|part| part.0 == value.name));
            (has || !forms.is_part(value.name)) && self.there(arg)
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
